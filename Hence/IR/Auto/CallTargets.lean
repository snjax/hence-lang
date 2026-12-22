import Std.Data.TreeSet.Lemmas
import Hence.World.TailCheck
import Hence.IR.Region.Suffix
import Hence.World.CodeDirect
import Hence.IR.Auto.FrameSupport
import Hence.Proof.Bundle.Network

/-! Resolve CALL-family destinations across stack shuffles, conditionals and
    jumps. Each continuation checks the actual instruction stream from PC 0.
    Unknown destinations and an exhausted analysis budget fail closed. -/
namespace Hence.IR.Auto.CallTargets
open World World.Execution EVM.TailCheck

private def permits (keys : List Address) (op : Nat) (xs : Stack) :=
  if op == 0xf1 || op == 0xf4 || op == 0xfa then
    match xs[1]? with
    | some (some a) => keys.contains (Fin.ofNat _ a)
    | _ => false
  else true

-- Preserve the 256-bit result only for two known operands.
private def fold (fn : Nat → Nat → Nat) (xs : Stack) : Option Nat :=
  match xs with
  | some x :: some y :: _ => some (fn x y)
  | _ => none

-- Each comparison has exactly two possible words. Visit both, even when
-- one of them appears infeasible from a previous comparison.
private def flagWith {α : Type} (both : α → (Unit → α) → α) (xs : Stack) (go : Stack → α) :=
  both (go (some 0 :: xs)) (fun _ => go (some 1 :: xs))

private def basic {α : Type} (status : Bool → α) (both : α → (Unit → α) → α)
    (code : Bytes) (pc op : Nat) (xs : Stack) (k : Nat → Stack → α) : α :=
  let go := k (pc+1)
  match op with
  | 0x01 => go (fold (fun x y => (x + y) % EVM.modulus) xs :: xs.drop 2)
  | 0x02 => go (fold (fun x y => (x * y) % EVM.modulus) xs :: xs.drop 2)
  | 0x10 | 0x11 | 0x12 | 0x13 | 0x14 => flagWith both (xs.drop 2) go
  | 0x15 => flagWith both (xs.drop 1) go
  | 0x35 => go (none :: xs.drop 1)
  | 0x36 => go (none :: xs)
  | 0x37 => go (xs.drop 3)
  | 0xf4 => go (none :: xs.drop 6)
  | _ => EVM.TailCheck.successors status both code 0 pc op xs k

private def branch := basic id (fun x y => x && y ())
private def flag := flagWith (fun x y => x && y ())

-- The graph has a global search budget. Explore every possible index of
-- a word-sized lookup, including indices made infeasible by a sparse mask.
private def splitMask {α : Type} (both : α → (Unit → α) → α) (xs : Stack) (go : Stack → α) :
    Nat → α
  | 0 => go (some 0 :: xs)
  | n+1 => both (go (some (n+1) :: xs)) (fun _ => splitMask both xs go n)

private def masked {α : Type} (both : α → (Unit → α) → α) (xs : Stack) (go : Stack → α) : α :=
  match xs[0]? with
  | some (some m) => if m < 32 then splitMask both (xs.drop 2) go m else go (none :: xs.drop 2)
  | _ => go (none :: xs.drop 2)

-- Last pass tracks a small scratch table of known target words. A
-- partial overlap invalidates the whole entry, including at offset +31.
private abbrev Saved := List (Nat × Nat)
private inductive Mode where
  | base | operands | memory
  deriving BEq

private def load (slot : Saved) (xs : Stack) :=
  match xs with
  | some off :: _ => (slot.find? fun (e : Nat × Nat) => e.1 == off).map Prod.snd
  | _ => none

private def apart (off : Nat) (slot : Saved) :=
  slot.filter fun (dst,_) => decide (dst + 32 ≤ off ∨ off + 32 ≤ dst)

private def scratch (keys : List Address) (store : Bool) (xs : Stack) (slot : Saved) : Saved :=
  match xs with
  | some off :: tail =>
    let rest := apart off slot
    if store then
      match tail with
      | some x :: _ =>
        if keys.contains (Fin.ofNat _ x) then (off,x % EVM.modulus) :: rest.take 3 else rest
      | _ => rest
    else rest
  | _ => []

private abbrev clean (op : Nat) : Prop :=
  op = 0x30 ∨ op = 0x33 ∨
    ((EVM.fixedOpcode op = true ∨ 0 < EVM.width op ∨ 0x80 ≤ op ∧ op ≤ 0x9f) ∧
      op ≠ 0x39 ∧ op ≠ 0x51 ∧ op ≠ 0x52)

private def codeWord (code : EVM.Bytes) (xs : Stack) : Saved :=
  match xs with
  | some dst :: some src :: some 32 :: _ => [(dst, EVM.read 32 (EVM.slice code src 32))]
  | _ => []

private def remember (keys : List Address) (mode : Mode) (code : Bytes)
    (op : Nat) (xs : Stack) (slot : Saved) : Saved :=
  if mode == .memory then
    if op = 0x52 ∨ op = 0x51 then scratch keys (op == 0x52) xs slot
    else if clean op then slot else []
  else if op = 0x39 then codeWord code xs
  else if op = 0x5f ∨ 0 < EVM.width op then slot
  else []

private def successors {α : Type} (status : Bool → α) (both : α → (Unit → α) → α)
    (code : Bytes) (pc op : Nat) (xs : Stack) (slot : Saved) (k : Nat → Stack → α) : α :=
  match op with
  | 0x51 => k (pc+1) (load slot xs :: xs.drop 1)
  | 0x16 => masked both xs (k (pc+1))
  | 0x1a => k (pc+1) (fold EVM.byteAt xs :: xs.drop 2)
  | 0x1b => k (pc+1) (fold (fun x y => if x < 256 then (y <<< x) % EVM.modulus else 0) xs :: xs.drop 2)
  | 0x10 =>
    match fold (fun x y => EVM.flag (x < y)) xs with
    | some n => k (pc+1) (some n :: xs.drop 2)
    | none => flagWith both (xs.drop 2) (k (pc+1))
  | 0x57 =>
    match xs with
    | some dst :: some c :: rest => k (if c = 0 then pc+1 else dst) rest
    | _ => basic status both code pc op xs k
  | _ => basic status both code pc op xs k

private def graphBranch := successors id (fun x y => x && y ())

-- A depth bound alone could permit an exponential amount of work. Charge
-- every branch point separately, including the two comparison results.
private def charge (op : Nat) := if op = 0x57 ∨ 0x10 ≤ op ∧ op ≤ 0x15 then 1 else 0

private def walk (keys : List Address) (code : Bytes) : Nat → Nat → Nat → Stack → Bool
  | 0, _, _, _ => false
  | depth+1, splits, pc, xs =>
    let op := (code[pc]?.getD 0).toNat
    permits keys op xs && decide (charge op ≤ splits) &&
      branch code pc op xs (walk keys code depth (splits - charge op))

-- A point includes the PC, stack and recorded words. Different targets at
-- the same PC generate distinct obligations, even inside a loop.
attribute [local instance] lexOrd
private abbrev Point := Nat × Stack × Saved
private abbrev Table := Std.TreeSet Point
private structure Keep where
  known : Std.TreeSet Nat
  mode : Mode

-- First retain only jump destinations and installed low-160 targets at
-- joins. On retry, retain two known operands before PUSH or a folded
-- binary operation. Keeping all constants can unroll counting loops.
private def normalize (code : Bytes) (keep : Keep) (pc : Nat) (xs : Stack) :=
  if code[pc]? == some 0x5b then
    let next := (code[pc+1]?.getD 0).toNat
    let operands := keep.mode == .operands && (next == 1 || next == 2 || next == 0x1a ||
      next == 0x5f || 0 < EVM.width next)
    -- Retain word offsets and small bounds, forget the flag 1 on
    -- unrelated joins. Each surviving constant still needs a proof.
    xs.mapIdx fun i x => x.filter fun n =>
      (operands && i < 2) || (keep.mode == .memory && (n % 32 == 0 || 1 < n && n < 32)) ||
      keep.known.contains n || keep.known.contains (n % 2^160)
  else xs

private def point (code : Bytes) (keep : Keep) (pc : Nat) (xs : Stack) (slot : Saved) : Point :=
  (pc,normalize code keep pc xs,slot)

-- Untrusted proposal. Incomplete search, unknown instruction or a
-- spurious collision cannot discharge a missing successor in validate.
-- Charge queued points as well as popped points. If a limit is reached,
-- return the empty proposal, which cannot even certify the entry state.
private def collect (keys : List Address) (code : Bytes) (keep : Keep) :
    Nat → Nat → Table → List Point → Table
  | _, _, seen, [] => seen
  | 0, _, _, _ => {}
  | fuel+1, budget, seen, pt :: todo =>
    if seen.contains pt then collect keys code keep fuel budget seen todo
    else if pt.2.1.length > 96 then {}
    else
      let op := (code[pt.1]?.getD 0).toNat
      if !permits keys op pt.2.1 then {} else
      let slot := remember keys keep.mode code op pt.2.1 pt.2.2
      let more := successors (fun _ => []) (fun xs ys => xs ++ ys ()) code pt.1 op
        pt.2.1 pt.2.2 (fun pc xs => [point code keep pc xs slot])
      if more.length > budget then {} else
      collect keys code keep fuel (budget - more.length) (seen.insert pt) (more ++ todo)

private def validate (keys : List Address) (code : Bytes) (keep : Keep) (states : Table) : Bool :=
  states.contains (0,[],[]) && states.toList.all fun (pc,xs,slot) =>
    let op := (code[pc]?.getD 0).toNat
    permits keys op xs &&
      graphBranch code pc op xs slot (fun i ys =>
        states.contains (point code keep i ys (remember keys keep.mode code op xs slot)))

private def graph (keys : List Address) (code : Bytes) (mode : Mode) : Bool :=
  if mode == .memory && !(code.contains 0x52 && code.contains 0x51) then false else
  let retain : Keep := ⟨.ofList (EVM.jumpdests code ++ keys.map Fin.val), mode⟩
  let budget := 32768
  validate keys code retain (collect keys code retain budget budget {} [(0,[],[])])

/-- The literal scan and short bounded walk avoid materializing a graph
    on small programs. For larger paths, prove a finite invariant. -/
def checks (keys : List Address) (code : Bytes) :=
  Coverage.Direct.checks keys code || FrameSupport.localOnly code ||
    (walk keys code 64 8 0 [] || [Mode.base,.operands,.memory].any (graph keys code))

/-- Check the entire installed table, including unreachable peers. Duplicate
    entries could make the installation premise contradictory. -/
def closed (table : List (Address × Bytes)) :=
  let keys := table.map Prod.fst
  decide keys.Nodup && table.all fun (addr, code) =>
    !Calls.precompile addr && FrameSupport.accepts code && checks keys code

variable {xs : Stack} {p : Process} {k : Nat → Stack → Bool}

private theorem folded (fn : Nat → Nat → Nat) {x y : Nat} {ys : List Nat}
    (fit : Fits xs (x::y::ys)) :
    Fits (fold fn xs :: xs.drop 2) (fn x y :: ys) := by
  rintro (_|i) n h
  · change some (fold fn xs) = some (some n) at h
    unfold fold at h
    split at h <;> try (cases Option.some.inj h; done)
    obtain rfl := Option.some.inj (fit 0 _ rfl)
    obtain rfl := Option.some.inj (fit 1 _ rfl)
    exact Option.some.inj h
  exact fit.drop 2 i n h

private theorem flagged {ys : List Nat} {go : Stack → Bool}
    (test : Prop) [Decidable test] (ok : flag xs go = true) (fit : Fits xs ys) :
    ∃ zs, go zs = true ∧ Fits zs (EVM.flag test :: ys) := by
  unfold EVM.flag
  obtain ⟨zero,one⟩ := Bool.and_eq_true_iff.mp ok
  split
  · exact ⟨_,one,by rintro (_|i) _ h; exact Option.some.inj h; exact fit i _ h⟩
  exact ⟨_,zero,by rintro (_|i) _ h; exact Option.some.inj h; exact fit i _ h⟩

private theorem advanceFlag {ys : List Nat} {cost guard : Nat} {j : State}
    {test : Prop} [Decidable test] (ok : flag xs (k (p.cpu.pc+1)) = true) (fit : Fits xs ys) :
    Tail.After p k (advance p cost guard
      ⟨p.cpu.pc+1,EVM.flag test :: ys,p.cpu.memory⟩ j) := by
  obtain ⟨zs,pass,fits⟩ := flagged test ok fit
  exact Tail.advanced pass fits

private theorem delegate (op : opcode p = 0xf4) (ok : k (p.cpu.pc+1) (none::xs.drop 6) = true)
    (fit : Fits xs p.cpu.stack) : Tail.After p k (step p) := by
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change Tail.After p k (Execution.extra p)
  rw [Execution.extra]
  dsimp only
  rw [op]
  change Tail.After p k (Tail.callAction (Calls.beginCall p))
  unfold Calls.beginCall
  dsimp only
  split <;> try exact True.intro
  next msg parsed =>
    change Calls.parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack = .call msg at parsed
    unfold Calls.parse at parsed
    rw [op] at parsed
    split at parsed <;> try contradiction
    all_goals
      rename_i st
      rw [st] at fit
      cases parsed
      exact Tail.invoked _ ok (fit.drop 6)

private theorem progress (ok : branch (image p) p.cpu.pc (opcode p) xs k = true)
    (fit : Fits xs p.cpu.stack) : Tail.After p k (step p) := by
  unfold branch basic at ok
  dsimp only at ok
  split at ok
  rotate_right 2
  · exact delegate (by assumption) ok fit
  · exact Tail.progress (size:=0) ok fit
  case h_11 op => -- CALLDATACOPY
    unfold opcode at op
    rw [step,EVM.Storage.step,EVM.step]
    dsimp only
    rw [op]
    change Tail.After p k (Execution.extra p)
    rw [Execution.extra]
    dsimp only
    rcases eq : p.cpu.stack with _|⟨x,_|⟨y,_|⟨z,ys⟩⟩⟩ <;>
      rw [op] <;> try exact True.intro
    rw [eq] at fit
    change Tail.After p k (copy p _ _ _ _ _)
    unfold copy
    dsimp only
    split
    · exact True.intro
    exact Tail.advanced ok (fit.drop 3)
  all_goals
    rename_i op
    unfold opcode at op
    rcases eq : p.cpu.stack with _|⟨x,_|⟨y,ys⟩⟩ <;>
      rw [eq] at fit <;>
      (rw [step,EVM.Storage.step,EVM.step]; dsimp only; rw [op,eq]) <;>
      try exact True.intro
  · exact Tail.advanced ok (folded (fun x y => (x + y) % EVM.modulus) fit)
  · exact Tail.advanced ok (folded (fun x y => (x * y) % EVM.modulus) fit)
  iterate 5 exact advanceFlag ok (fit.drop 2)
  iterate 2 exact advanceFlag ok (fit.drop 1)
  iterate 2 exact Tail.advanced ok ((fit.drop 1).unknown _)
  all_goals exact Tail.advanced ok (fit.unknown _)

private theorem maskRanges {xs : Stack} {go : Stack → Bool} {m v : Nat}
    (all : splitMask (fun a b => a && b ()) xs go m = true) (bound : v ≤ m) :
    go (some v :: xs) = true := by
  induction m with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero bound
    exact all
  | succ m ih =>
    obtain ⟨this,rest⟩ := Bool.and_eq_true_iff.mp all
    rcases Nat.eq_or_lt_of_le bound with rfl | lt
    · exact this
    exact ih rest (Nat.le_of_lt_succ lt)

private theorem masked_ok {xs : Stack} {x y : Nat} {ys : List Nat} {go : Stack → Bool}
    (ok : masked (fun a b => a && b ()) xs go = true) (fit : Fits xs (x::y::ys)) :
    ∃ zs, go zs = true ∧ Fits zs ((x &&& y)::ys) := by
  unfold masked at ok
  split at ok
  · rename_i n exactMask
    obtain rfl := Option.some.inj (fit 0 _ exactMask)
    split at ok
    · exact ⟨_,maskRanges ok Nat.and_le_left,
        by rintro (_|i) _ h; exact Option.some.inj h; exact fit.drop 2 i _ h⟩
    exact ⟨_,ok,(fit.drop 2).unknown _⟩
  exact ⟨_,ok,(fit.drop 2).unknown _⟩

attribute [local irreducible] EVM.read EVM.write

private def FitsWord (slot : Saved) (mem : Bytes) :=
  ∀ off value, (off,value) ∈ slot →
    off + 32 ≤ mem.length ∧ EVM.read 32 (mem.drop off) = value

private theorem empty (m : Bytes) : FitsWord [] m := by simp [FitsWord]

private theorem sized (data : EVM.Bytes) (off n : Nat) : (EVM.slice data off n).length = n := by
  simp only [EVM.slice,List.length_append,List.length_replicate,List.length_take]
  omega

private theorem putWord {data : Bytes} (m : Bytes) (off : Nat) (size : data.length = 32) :
    off + 32 ≤ (EVM.put m off data).length ∧
      EVM.read 32 ((EVM.put m off data).drop off) = EVM.read 32 data := by
  simp only [EVM.put,show data.isEmpty = false from List.isEmpty_eq_false_iff.mpr (by rintro rfl; contradiction),
    Bool.false_eq_true,ite_false,List.length_append,sized,size]
  exact ⟨by omega,by
    rw [List.append_assoc,List.drop_append_of_le_length (by simp [sized]),
      List.drop_of_length_le (by simp [sized]),List.nil_append,IR.Region.readAppend _ (by omega)]⟩

-- A disjoint write may also expand memory. For an old, fully backed
-- word, either the prefix or the suffix must still contain all its bytes.
private theorem apartPut {data m : Bytes} {slot : Saved} (word : FitsWord slot m)
    (off : Nat) (size : data.length = 32) : FitsWord (apart off slot) (EVM.put m off data) := by
  intro dst v mem
  obtain ⟨hit,disjoint⟩ := List.mem_filter.mp mem
  obtain ⟨backed,eq⟩ := word dst v hit
  simp only [EVM.put,show data.isEmpty = false from List.isEmpty_eq_false_iff.mpr (by rintro rfl; contradiction),
    Bool.false_eq_true,ite_false,List.length_append,sized,size,List.length_drop]
  refine ⟨by omega,?_⟩
  rcases of_decide_eq_true disjoint with left|right
  · have room : dst + 32 ≤ (m.take off).length := by rw [List.length_take]; omega
    rw [List.append_assoc,EVM.slice,List.drop_zero,List.append_assoc,
      List.drop_append_of_le_length (by omega),
      IR.Region.readAppend _ (by rw [List.length_drop]; omega)]
    rw [← List.take_append_drop off m,List.drop_append_of_le_length (by omega),
      IR.Region.readAppend _ (by rw [List.length_drop]; omega)] at eq
    exact eq
  · rw [List.drop_append,List.drop_of_length_le (by simp [sized,size]; omega),
      List.nil_append,List.drop_drop,List.length_append,sized,size,
      Nat.add_sub_of_le right]
    exact eq

private theorem readWord {xs : Stack} {off : Nat} {ys : List Nat} {slot : Saved} {m : Bytes}
    (fit : Fits xs (off::ys)) (ready : FitsWord slot m) :
    Fits (load slot xs :: xs.drop 1) (EVM.read 32 (m.drop off)::ys) := by
  rintro (_|i) n h
  · change some (load slot xs) = some (some n) at h
    unfold load at h
    split at h <;> try (cases Option.some.inj h; done)
    obtain rfl := Option.some.inj (fit 0 _ rfl)
    obtain ⟨⟨dst,v⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp (Option.some.inj h)
    have same := List.find?_some hit
    change (dst == off) = true at same
    replace same := beq_iff_eq.mp same
    subst dst
    exact congrArg some (ready _ _ (List.mem_of_find?_eq_some hit)).2
  exact fit.drop 1 i n h

private theorem scratchStore {xs : Stack} {off x : Nat} {ys : List Nat}
    {slot : Saved} {m : Bytes} {keys : List Address}
    (fit : Fits xs (off::x::ys)) (word : FitsWord slot m) :
    FitsWord (scratch keys true xs slot) (EVM.put m off (EVM.write 32 x)) := by
  have old := apartPut word off (EVM.write_length 32 x)
  unfold scratch
  split <;> try exact empty _
  obtain rfl := Option.some.inj (fit 0 _ rfl)
  simp only [ite_true]
  split <;> try exact old
  obtain rfl := Option.some.inj (fit 1 _ rfl)
  split <;> try exact old
  intro d v mem
  rcases List.mem_cons.mp mem with h|h
  · cases h
    simpa only [EVM.read_write] using putWord m off (EVM.write_length 32 x)
  exact old _ _ (List.mem_of_mem_take h)

private theorem scratchLoad {xs : Stack} {off : Nat} {ys : List Nat}
    {slot : Saved} {m : Bytes} {keys : List Address}
    (fit : Fits xs (off::ys)) (word : FitsWord slot m) :
    FitsWord (scratch keys false xs slot) (EVM.put m off (EVM.slice m off 32)) := by
  unfold scratch
  split <;> try exact empty _
  obtain rfl := Option.some.inj (fit 0 _ rfl)
  exact apartPut word off (sized m off 32)

private def untouched (op : Nat) (m : Bytes) : EVM.Action → Prop
  | .next _ b => b.memory = m
  | .unsupported => EVM.fixedOpcode op = false ∧ EVM.width op = 0 ∧ (op < 0x80 ∨ 0x9f < op)
  | _ => True

-- Derive the no-write rule from the actual local instruction semantics.
set_option maxHeartbeats 1000000 in
private theorem untouchedStep (code : Bytes) (i : EVM.Input) (f : EVM.Frame)
    (skip : (code[f.pc]?.getD 0).toNat ≠ 0x39 ∧
      (code[f.pc]?.getD 0).toNat ≠ 0x51 ∧ (code[f.pc]?.getD 0).toNat ≠ 0x52) :
    untouched (code[f.pc]?.getD 0).toNat f.memory (EVM.step code i f) := by
  unfold EVM.step
  dsimp only
  generalize (code[f.pc]?.getD 0).toNat = op at *
  obtain ⟨_,_,_⟩ := skip
  split <;> repeat' first | contradiction | exact True.intro | rfl | split
  exact ⟨Bool.eq_false_iff.mpr (by assumption),by omega,by omega⟩

private theorem noWrite {p q : Process} (safe : clean (opcode p)) (move : step p = .next q) :
    q.cpu.memory = p.cpu.memory := by
  rcases safe with op|op|⟨ordinary,skip⟩
  · rw [step_address op,advance] at move
    split at move <;> cases move
    rfl
  · unfold opcode at op
    rw [step,EVM.Storage.step,EVM.step] at move
    dsimp only at move
    rw [op] at move
    change advance p 2 0 ⟨p.cpu.pc+1, (context p.journal p.env).caller :: p.cpu.stack,p.cpu.memory⟩
      (patch p.journal p.env.owner (project p.journal p.env.owner)) = .next q at move
    rw [advance] at move
    split at move <;> cases move
    rfl
  · unfold opcode at skip
    have h := untouchedStep (image p) (Pure.input p.env) p.cpu skip
    rw [step,EVM.Storage.step] at move
    cases act : EVM.step (image p) (Pure.input p.env) p.cpu <;>
      rw [act] at h move <;> try contradiction
    · simp only [advance] at move
      split at move <;> cases move
      exact h
    · simp only at move
      split at move <;> contradiction
    obtain ⟨fixed,width,range⟩ := h
    unfold opcode at ordinary
    rcases ordinary with one|more|stack
    · exact Bool.noConfusion (one.symm.trans fixed)
    · exact False.elim (Nat.not_lt.mpr (Nat.le_of_eq width) more)
    omega

private theorem scratchMove {xs : Stack} {slot : Saved} {p q : Process} {keys : List Address}
    (fit : Fits xs p.cpu.stack) (word : FitsWord slot p.cpu.memory)
    (move : step p = .next q) (op : opcode p = 0x52 ∨ opcode p = 0x51) :
    FitsWord (scratch keys (opcode p == 0x52) xs slot) q.cpu.memory := by
  unfold opcode at *
  rcases op with op|op <;> rw [op] <;>
    rcases st : p.cpu.stack with _|⟨x,_|⟨y,ys⟩⟩ <;> rw [st] at fit <;>
    (rw [step,EVM.Storage.step,EVM.step] at move; dsimp only at move; rw [op,st] at move) <;>
    try contradiction
  all_goals
    simp only [advance] at move
    split at move <;> cases move
    first | exact scratchStore fit word | exact scratchLoad fit word

private theorem saved {xs : Stack} {p q : Process} (op : opcode p = 0x39)
    (fit : Fits xs p.cpu.stack) (move : step p = .next q) :
    FitsWord (codeWord (image p) xs) q.cpu.memory := by
  intro dst value h
  unfold codeWord at h
  split at h <;> try contradiction
  next d s rest =>
    cases List.mem_singleton.mp h
    have hd := fit 0 _ rfl
    have mid := fit 1 _ rfl
    have last := fit 2 _ rfl
    rcases eq : p.cpu.stack with _|⟨x,_|⟨y,_|⟨z,ys⟩⟩⟩ <;>
      rw [eq] at hd mid last <;> try contradiction
    obtain rfl := Option.some.inj hd
    obtain rfl := Option.some.inj mid
    obtain rfl := Option.some.inj last
    have actual : step p = advance p (3+3*EVM.words 32+EVM.expand p.cpu.memory x 32) 0
        ⟨p.cpu.pc+1,ys,EVM.put p.cpu.memory x (EVM.slice (image p) y 32)⟩ p.journal := by
      apply step_pure
      unfold opcode at op
      rw [EVM.step]
      dsimp only
      rw [op,eq]
      rfl
    rw [actual,advance] at move
    split at move <;> try contradiction
    cases move
    exact putWord _ _ (sized _ _ 32)

variable {mode : Mode} {peers : List Address}

private theorem remembers {xs : Stack} {slot : Saved} {p q : Process}
    (fit : Fits xs p.cpu.stack) (word : FitsWord slot p.cpu.memory) (move : step p = .next q) :
    FitsWord (remember peers mode (image p) (opcode p) xs slot) q.cpu.memory := by
  unfold remember
  split
  · split
    · exact scratchMove fit word move (by assumption)
    split
    · rw [noWrite (by assumption) move]
      exact word
    exact empty _
  split
  · exact saved (by assumption) fit move
  split
  · rename_i op
    rcases op with zero|literal
    · rw [Coverage.Direct.pushZero zero,advance] at move
      split at move <;> cases move
      exact word
    · rw [Coverage.Direct.push literal,advance] at move
      split at move <;> cases move
      exact word
  exact empty _

private theorem forget {xs : Stack} {slot : Saved} {p : Process} {t : Call} (a : Outcome)
    (move : step p = .enter t) :
    FitsWord (remember peers mode (image p) (opcode p) xs slot) (resume t a).cpu.memory := by
  have op := (Coverage.Direct.target_stack move).1
  simp only [Bool.or_eq_true,beq_iff_eq] at op
  rcases op with (h|h)|h <;> rw [h] <;> cases mode <;> exact empty _

private theorem graphProgress {slot : Saved}
    (ok : graphBranch (image p) p.cpu.pc (opcode p) xs slot k = true) (word : FitsWord slot p.cpu.memory)
    (fit : Fits xs p.cpu.stack) : Tail.After p k (step p) := by
  unfold graphBranch successors at ok
  split at ok
  rotate_right 1
  · exact progress ok fit
  rotate_right 1
  · rename_i op
    split at ok
    · rename_i dest c rest
      have destination := fit 0 _ rfl
      have cond := fit 1 _ rfl
      unfold opcode at op
      rcases eq : p.cpu.stack with _|⟨x,_|⟨y,ys⟩⟩ <;>
        rw [eq] at fit destination cond <;> try contradiction
      obtain rfl := Option.some.inj destination
      obtain rfl := Option.some.inj cond
      rw [step,EVM.Storage.step,EVM.step]
      dsimp only
      rw [op,eq]
      cases y
      · exact Tail.advanced ok (fit.drop 2)
      by_cases legal : x ∈ EVM.jumpdests (image p)
      · simp only [legal,ite_true]
        exact Tail.advanced ok (fit.drop 2)
      simp only [legal,ite_false]
      exact True.intro
    exact progress ok fit
  all_goals
    rename_i op
    unfold opcode at op
    rcases eq : p.cpu.stack with _|⟨x,_|⟨y,ys⟩⟩ <;>
      rw [eq] at fit <;>
      (rw [step,EVM.Storage.step,EVM.step]; dsimp only; rw [op,eq]) <;>
      try exact True.intro
  iterate 2 exact Tail.advanced ok (readWord fit word)
  · obtain ⟨zs,pass,fits⟩ := masked_ok ok fit
    exact Tail.advanced pass fits
  · exact Tail.advanced ok (folded EVM.byteAt fit)
  · exact Tail.advanced ok (folded (fun x y => if x < 256 then (y <<< x) % EVM.modulus else 0) fit)
  have less := folded (fun x y => EVM.flag (x < y)) fit
  split at ok
  · rename_i n known
    rw [known] at less
    exact Tail.advanced ok less
  exact advanceFlag ok (fit.drop 2)

variable {keys : List Address} {j : State} {f : Frame} {ticket : Call}

private def Seen (keys : List Address) (p : Process) : Prop :=
  ∃ depth splits xs, walk keys (image p) depth splits p.cpu.pc xs = true ∧ Fits xs p.cpu.stack

private theorem seen (ok : walk keys (j.ledger.code f.codeAt) 64 8 0 [] = true)
    (path : Coverage.Reached (start j f) p) : Seen keys p := by
  induction path with
  | start => exact ⟨64,8,[],ok,by simp [Fits]⟩
  | @next prev next _ move ih =>
    obtain ⟨_|n,s,xs,h,fit⟩ := ih
    · contradiction
    rw [walk] at h
    have ready := progress (Bool.and_eq_true_iff.mp h).2 fit
    rw [move] at ready
    obtain ⟨_,ys,accepted,fits⟩ := ready
    unfold Seen
    rw [next_image move]
    exact ⟨n,_,ys,accepted,fits⟩
  | @returned prev t a _ move ran ih =>
    obtain ⟨_|n,s,xs,h,fit⟩ := ih
    · contradiction
    rw [walk] at h
    have ready := progress (Bool.and_eq_true_iff.mp h).2 fit
    rw [move] at ready
    obtain ⟨_,ys,accepted,fits⟩ := ready a
    unfold Seen
    rw [resume_image move ran]
    exact ⟨n,_,ys,accepted,fits⟩

private theorem weakened {code : Bytes} {pc : Nat} {keep : Keep} {ys : List Nat}
    (fit : Fits xs ys) : Fits (normalize code keep pc xs) ys := by
  unfold normalize
  split
  · intro i n h
    apply fit
    rw [List.getElem?_mapIdx] at h
    obtain ⟨_,eq,kept⟩ := Option.map_eq_some_iff.mp h
    exact eq.trans (congrArg some (Option.filter_eq_some_iff.mp kept).1)
  exact fit

private def Tracks (states : Table) (p : Process) :=
  ∃ xs slot, (p.cpu.pc,xs,slot) ∈ states ∧ Fits xs p.cpu.stack ∧ FitsWord slot p.cpu.memory

private theorem graphSeen {keep : Keep} {states : Table}
    (ok : validate keys (j.ledger.code f.codeAt) keep states = true)
    (path : Coverage.Reached (start j f) p) :
    ∃ xs, permits keys (opcode p) xs = true ∧ Fits xs p.cpu.stack := by
  obtain ⟨root,all⟩ := Bool.and_eq_true_iff.mp ok
  have row {q : Process} (before : Coverage.Reached (start j f) q) {xs : Stack}
      {slot : Saved} (mem : (q.cpu.pc,xs,slot) ∈ states) := by
    have h := List.all_eq_true.mp all _ (Std.TreeSet.mem_toList.mpr mem)
    change (permits keys _ _ && graphBranch _ _ _ _ _ _) = true at h
    rw [show j.ledger.code f.codeAt = image q from before.same.symm] at h
    exact Bool.and_eq_true_iff.mp h
  suffices Tracks states p by
    obtain ⟨xs,slot,mem,fit,_⟩ := this
    exact ⟨_,(row path mem).1,fit⟩
  induction path with
  | start => exact ⟨[],[],Std.TreeSet.contains_iff_mem.mp root,by simp [Fits],by simp [FitsWord]⟩
  | @next prev q before move ih | @returned prev t a before move _ ih =>
    obtain ⟨xs,slot,mem,fit,word⟩ := ih
    have ready := graphProgress (row before mem).2 word fit
    rw [move] at ready
    first | obtain ⟨_,ys,accepted,fits⟩ := ready | obtain ⟨_,ys,accepted,fits⟩ := ready a
    refine ⟨_,_,Std.TreeSet.contains_iff_mem.mp accepted,weakened fits,?_⟩
    first | exact remembers fit word move | exact forget _ move

private theorem traced (ok : walk keys (j.ledger.code f.codeAt) 64 8 0 [] = true ∨
    ∃ policy, graph keys (j.ledger.code f.codeAt) policy = true)
    (path : Coverage.Reached (start j f) p) :
    ∃ xs, permits keys (opcode p) xs = true ∧ Fits xs p.cpu.stack := by
  rcases ok with walked | loop
  · obtain ⟨_|n,s,xs,h,fit⟩ := seen walked path
    · contradiction
    rw [walk] at h
    exact ⟨xs,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1,fit⟩
  obtain ⟨_,loop⟩ := loop
  unfold graph at loop
  split at loop <;> try contradiction
  exact graphSeen loop path

theorem target (checked : checks keys (j.ledger.code f.codeAt) = true)
    (path : Coverage.Reached (start j f) p) (move : step p = .enter ticket) :
    ticket.child.codeAt ∈ keys := by
  obtain ⟨called,x,stack,addr⟩ := Coverage.Direct.target_stack move
  simp only [checks,Bool.or_eq_true] at checked
  rcases checked with (direct|leaf)|checked
  · exact Coverage.Direct.target direct path move
  · have localStep : Coverage.localOpcode (opcode p) = true :=
      InstructionScan.reachedImage (rule:=fun _ => Coverage.localOpcode)
        leaf (fun _ => rfl) rfl path
    simp only [Coverage.localOpcode,Bool.and_eq_true,bne_iff_ne] at localStep
    simp [localStep.1.1.2,localStep.1.2,localStep.2] at called
  have covered := checked.imp_right fun h =>
    let ⟨mode,_,ok⟩ := List.any_eq_true.mp h
    Exists.intro mode ok
  obtain ⟨xs,allowed,fit⟩ := traced covered path
  unfold permits at allowed
  rw [ite_eq_left called] at allowed
  split at allowed <;> try contradiction
  next a known =>
    cases Option.some.inj (stack.symm.trans (fit 1 a known))
    rw [addr]
    exact List.contains_iff_mem.mp allowed

variable {table : List (Address × Bytes)}

/-- Every reached execution frame uses a checked pair of address and code,
    including a delegated frame whose storage owner is another account. -/
theorem included (cert : closed table = true) (installed : Coverage.Direct.Installed table j)
    (root : f.codeAt ∈ table.map Prod.fst) {u : State} {g : Frame}
    (node : Coverage.Descendant j f u g) : (g.codeAt, u.ledger.code g.codeAt) ∈ table := by
  have rows := (Bool.and_eq_true_iff.mp cert).2
  have member : ∀ a ∈ table.map Prod.fst, (a, j.ledger.code a) ∈ table := by
    intro a mem
    obtain ⟨⟨addr, code⟩, pair, eq⟩ := List.mem_map.mp mem
    cases eq
    simpa only [installed _ pair] using pair
  induction node with
  | root => exact member _ root
  | @enter k g p t before reached move ih =>
    rw [(before.enter reached move).images]
    exact member _ (target (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows _ ih)).2 reached move)

/-- The canonical interpreter always produces a receipt. No oracle for
    successful nested calls, gas lower bound or calldata premise is needed. -/
theorem total (cert : closed table = true) (installed : Coverage.Direct.Installed table j)
    (root : f.codeAt ∈ table.map Prod.fst) : ∃ a, run j f = some a := by
  cases done : run j f with
  | some a => exact ⟨a,rfl⟩
  | none =>
    obtain ⟨x,node,why⟩ := FrameSupport.missing_iff.mp done
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2 _ (included cert installed root node)
    have good := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp row).1
    have ordinary : Calls.precompile x.frame.codeAt = false := by
      simpa only [Bool.not_eq_true'] using good.1
    cases e : x.before <;> rw [e] at why
    · exact False.elim (Bool.noConfusion (why.symm.trans ordinary))
    obtain ⟨_,path,bad⟩ := why
    exact (FrameSupport.supported (InstructionScan.reachedImage (rule:=fun _ => Coverage.opcode)
      good.2 (fun _ => rfl) rfl path) bad).elim

/-- Exact post-deployment images suffice for arbitrary invocation histories. -/
theorem execute {sender : Address} {nonce : Nat} {ds : List Proof.Bundle.Item}
    (cert : Proof.Bundle.Certified sender nonce ds) (valid : closed (Proof.Bundle.images ds) = true) :
    Proof.Bundle.Executes sender ds :=
  cert.execute_of_total fun _ _ => total valid

end Hence.IR.Auto.CallTargets
