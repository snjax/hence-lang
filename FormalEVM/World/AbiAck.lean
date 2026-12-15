import FormalEVM.World.AbiAckPaths
import FormalEVM.World.StaticInline

/-! Two ABI conventions for tokens. Strict acknowledgements require exactly one
    canonical true word. Compatibility mode also accepts a successful empty
    return. In particular caller success alone says nothing about token balances. -/
namespace FormalEVM.World.Execution.AbiCall
open Calls IR
set_option maxRecDepth 9000
set_option maxHeartbeats 125000

inductive Ack
  | direct
  | strict
  | optional (truth : Nat)
  | shared (via truth : Nat)
  deriving Repr, DecidableEq

def Ack.rest (mode : Ack) (pad ret : Nat) (xs : List Nat) :=
  match mode with
  | .direct => xs
  | .strict => ret::xs
  | _ => pad::ret::xs

/-- CALL consumes six arguments after GAS is removed, plus any helper state. -/
def Ack.consumed (mode : Ack) := 6 + (mode.rest 0 0 []).length

def Ack.compat : Ack → Bool
  | .direct | .strict => false
  | _ => true

def trueWord (out : Bytes) : Bool :=
  decide (out.length = 32) && decide (EVM.read 32 out = 1)

def Ack.allowed (mode : Ack) (ex : Exit) : Bool :=
  ex.success && ((mode.compat && decide ((data ex).length = 0)) || trueWord (data ex))

def wordCost (out : Bytes) :=
  1 + (21 + if out.length = 32 then 24 + (if EVM.read 32 out = 1 then 9 else 0) else 0)

def coinCost (ex : Exit) :=
  1 + (16 + if ex.success then 20 + (if (data ex).length = 0 then 9 else 11 + wordCost (data ex)) else 0)

/-- Cost before resumption or the shared rejection tail. -/
def Ack.price (mode : Ack) (ex : Exit) :=
  match mode with
  | .direct => 41
  | .strict => 16 + if ex.success then wordCost (data ex) else 0
  | .optional _ => coinCost ex
  | .shared _ _ => 11 + coinCost ex

def wordCheck (c : Bytes) (pc d : Nat) :=
  Region.sees c pc [.op 91] &&
  Region.sees c (pc+1) [.op 61,.lit 1 32,.op 24,.lit 1 d,.op 87] &&
  Region.sees c (pc+8) [.op 95,.op 81,.lit 1 1,.op 24,.lit 1 d,.op 87] &&
  Region.sees c (pc+16) [.op 91,.op 86]

def coinCheck (c : Bytes) (labels : List Nat) (pc d t : Nat) :=
  Region.sees c pc [.op 91] &&
  Region.sees c (pc+1) [.op 21,.lit 1 d,.op 87] &&
  Region.sees c (pc+5) [.op 80,.op 61,.op 21,.lit 2 (t+16),.op 87] &&
  Region.sees c (pc+12) [.lit 2 t,.op 86] &&
  decide (t ∈ labels) && decide (t+16 ∈ labels) && wordCheck c t d

def Ack.layout (mode : Ack) (c : Bytes) (labels : List Nat) (pc d : Nat) :=
  match mode with
  | .direct =>
    Region.sees c pc [.op 95,.op 81,.lit 1 1,.op 20,.op 22] &&
    Region.sees c (pc+6) [.op 61] && Region.sees c (pc+7) [.lit 1 32] &&
    Region.sees c (pc+9) [.op 20,.op 22,.op 21,.lit 1 d,.op 87]
  | .strict =>
    Region.sees c pc [.op 21,.lit 1 d,.op 87] && wordCheck c (pc+4) d
  | .optional t => coinCheck c labels pc d t
  | .shared via t =>
    Region.sees c pc [.lit 2 via,.op 86] && decide (via ∈ labels) && coinCheck c labels via d t

/-- Direct success falls through. Only a helper needs a JUMPDEST. -/
def Ack.resumeAt (mode : Ack) (labels : List Nat) (pc ret : Nat) :=
  match mode with
  | .direct => decide (ret = pc+15)
  | _ => decide (ret ∈ labels)

/-- The checked pc is the first instruction *after* the CALL. -/
def Ack.check (mode : Ack) (c : Bytes) (labels : List Nat) (pc d ret : Nat) :=
  mode.layout c labels pc d && decide (d ∈ labels) && mode.resumeAt labels pc ret &&
  Region.sees c d [.op 91,.op 95,.op 95,.op 253]

def Ack.settle (mode : Ack) (j : State) (q : Process) (ret : Nat) (xs : List Nat) (ex : Exit) :=
  if mode.allowed ex then
    if q.env.gas < mode.price ex then some ⟨j,.exception,0,q.observations⟩
    else eval j (skip q (mode.price ex) ret xs)
  else Gate.rejected j q (mode.price ex + 5)

variable {p : Process} {target : Address} {args : Bytes} {off pc d ret pad t : Nat} {xs : List Nat}
  {mode : Ack} {ex : Exit}

structure Payload (p : Process) (out : Bytes) : Prop where
  raw : p.returnData = out
  room : 32 ≤ p.cpu.memory.length
  word : 32 ≤ out.length → EVM.read 32 p.cpu.memory = EVM.read 32 out

theorem Follows.done {price : Nat} (done : Walk p price ret xs) :
    Follows p ret d xs price true := done

theorem Follows.fail {price : Nat} {ys : List Nat} (short : ys.length ≤ 1022)
    (failed : Walk p price d ys) : Follows p ret d xs price false := ⟨ys,short,failed⟩

private theorem truePath {out : Bytes} (start : p.cpu.pc = pc) (stack : p.cpu.stack = ret::xs)
    (ok : wordCheck (image p) pc d = true) (payload : Payload p out)
    (valid : d ∈ EVM.jumpdests (image p)) (back : ret ∈ EVM.jumpdests (image p))
    (width : xs.length ≤ 1019) :
    Follows p ret d xs (wordCost out) (trueWord out) := by
  simp only [wordCheck,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := ok
  have first := label start stack h1 (by simp;omega)
  let b := skip p 1 (pc+1) (ret::xs)
  have size : Walk b 21 (if out.length = 32 then pc+8 else d) (ret::xs) := by
    have path := StaticRead.guardSize (q:=b) (pc:=pc+1) (s:=ret::xs) rfl rfl h2 valid (by simp;omega)
    rw [show b.returnData = out from payload.raw] at path
    exact path
  unfold wordCost trueWord
  refine Follows.prepend first ?_
  by_cases full : out.length = 32
  · rw [ite_eq_left full] at size
    rw [ite_eq_left full,decide_eq_true full,Bool.true_and]
    generalize eq : EVM.read 32 out = v
    refine Follows.prepend (p:=b) (ret:=ret) (d:=d) (xs:=xs)
      (k:=24 + if v = 1 then 9 else 0)
      (yes:=decide (v = 1)) size ?_
    let e := skip b 21 (pc+8) (ret::xs)
    have word := guardTrue (p:=e) (pc:=pc+8) (s:=ret::xs) rfl rfl h3 valid payload.room (by simp;omega)
    rw [show EVM.read 32 e.cpu.memory = v from (payload.word (by omega)).trans eq] at word
    by_cases one : v = 1
    · rw [ite_eq_left one] at word
      rw [ite_eq_left one,decide_eq_true one]
      exact Follows.prepend (k:=9) (yes:=true) word (Follows.done (acknowledge (p:=skip e 24 (pc+16) (ret::xs))
        (pc:=pc+16) (ret:=ret) (xs:=xs) rfl rfl h4 back (by omega)))
    · rw [ite_eq_right one] at word
      rw [ite_eq_right one,decide_eq_false one]
      exact ⟨ret::xs,by simp;omega,word⟩
  · rw [ite_eq_right full] at size
    rw [ite_eq_right full,decide_eq_false full,Bool.false_and]
    exact ⟨ret::xs,by simp;omega,size⟩

private theorem coinPath (start : p.cpu.pc = pc)
    (stack : p.cpu.stack = (if ex.success then 1 else 0)::pad::ret::xs)
    (ok : coinCheck (image p) (EVM.jumpdests (image p)) pc d t = true)
    (payload : Payload p (data ex))
    (valid : d ∈ EVM.jumpdests (image p)) (back : ret ∈ EVM.jumpdests (image p))
    (width : xs.length ≤ 1019) :
    Follows p ret d xs (coinCost ex) ((Ack.optional t).allowed ex) := by
  simp only [coinCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,here⟩,ack⟩,more⟩ := ok
  have first := label start stack h1 (by simp;omega)
  let b := skip p 1 (pc+1) ((if ex.success then 1 else 0)::pad::ret::xs)
  have bit := status (p:=b) (pc:=pc+1) (s:=pad::ret::xs) (yes:=ex.success)
    rfl rfl h2 valid (by simp;omega)
  unfold coinCost
  refine Follows.prepend first ?_
  change Follows b ret d xs _ _
  by_cases passed : ex.success = true
  · rw [ite_eq_left passed] at bit
    simp only [Ack.allowed,Ack.compat,passed,ite_true,Bool.true_and]
    refine Follows.prepend (ret:=ret) (d:=d) (xs:=xs)
      (k:=20 + if (data ex).length = 0 then 9 else 11 + wordCost (data ex))
      (yes:=decide ((data ex).length = 0) || trueWord (data ex)) bit ?_
    let e := skip b 16 (pc+5) (pad::ret::xs)
    have empty := ifEmpty (p:=e) (pc:=pc+5) (s:=ret::xs) (a:=pad)
      rfl rfl h3 ack (by simp;omega)
    rw [show e.returnData = data ex from payload.raw] at empty
    by_cases none : (data ex).length = 0
    · rw [ite_eq_left none] at empty
      rw [ite_eq_left none,decide_eq_true none,Bool.true_or]
      simp only [wordCheck,Bool.and_eq_true] at more
      exact Follows.prepend (k:=9) (yes:=true) empty (Follows.done (acknowledge (p:=skip e 20 (t+16) (ret::xs)) (pc:=t+16)
        (ret:=ret) (xs:=xs) rfl rfl more.2 back (by omega)))
    · rw [ite_eq_right none] at empty
      rw [ite_eq_right none,decide_eq_false none,Bool.false_or]
      let v := skip e 20 (pc+12) (ret::xs)
      have branch := jump (p:=v) (pc:=pc+12) (s:=ret::xs) rfl rfl h4 here (by simp;omega)
      exact Follows.prepend empty (Follows.prepend branch
        (truePath (p:=skip v 11 t (ret::xs)) (pc:=t) (ret:=ret) (xs:=xs)
          rfl rfl more ⟨payload.raw,payload.room,payload.word⟩ valid back width))
  · rw [ite_eq_right passed] at bit
    rw [ite_eq_right passed]
    simp only [Ack.allowed,Bool.eq_false_iff.mpr passed,Bool.false_and]
    exact ⟨pad::ret::xs,by simp;omega,bit⟩

private theorem directPath (start : p.cpu.pc = pc)
    (stack : p.cpu.stack = (if ex.success then 1 else 0)::xs)
    (ok : Ack.direct.layout (image p) (EVM.jumpdests (image p)) pc d = true)
    (payload : Payload p (data ex))
    (valid : d ∈ EVM.jumpdests (image p)) (width : xs.length ≤ 1019) :
    Follows p (pc+15) d xs 41 (Ack.direct.allowed ex) := by
  simp only [Ack.layout,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨first,size⟩,mark⟩,guard⟩ := ok
  have word := checkedWord (s:=xs) (yes:=ex.success) start stack first payload.room width
  let b := ex.success && decide (EVM.read 32 p.cpu.memory = 1)
  let q := skip p 14 (pc+6) ((if b then 1 else 0)::xs)
  have tail := StaticRead.inlineGuard (q:=q) (pc:=pc+6) (xs:=xs) (d:=d) (short:=false)
    rfl b rfl size mark (by simp) guard valid width
  have eq : (b = true ∧ q.returnData.length = 32) ↔ Ack.direct.allowed ex = true := by
    have raw : q.returnData = data ex := payload.raw
    rw [raw]
    by_cases full : (data ex).length = 32
    · simp [b,Ack.allowed,Ack.compat,trueWord,full,payload.word (by omega)]
    · simp [Ack.allowed,Ack.compat,trueWord,full]
  refine Follows.prepend (k:=27) word ?_
  by_cases yes : Ack.direct.allowed ex = true
  · rw [ite_eq_left (eq.mpr yes)] at tail
    rw [yes]
    exact Follows.done tail
  · rw [ite_eq_right (mt eq.mp yes)] at tail
    rw [Bool.eq_false_iff.mpr yes]
    exact Follows.fail (ys:=xs) (by omega) tail

theorem Ack.follows (start : p.cpu.pc = pc)
    (stack : p.cpu.stack = (if ex.success then 1 else 0)::mode.rest pad ret xs)
    (ok : mode.layout (image p) (EVM.jumpdests (image p)) pc d = true)
    (payload : Payload p (data ex))
    (valid : d ∈ EVM.jumpdests (image p)) (back : mode.resumeAt (EVM.jumpdests (image p)) pc ret = true)
    (width : xs.length ≤ 1019) :
    Follows p ret d xs (mode.price ex) (mode.allowed ex) := by
  cases mode with
  | direct =>
    have eq : ret = pc+15 := of_decide_eq_true back
    subst ret
    exact directPath (ex:=ex) start stack ok payload valid width
  | strict =>
    simp only [resumeAt,decide_eq_true_eq] at back
    simp only [layout,Bool.and_eq_true] at ok
    have bit := status (s:=ret::xs) (yes:=ex.success) start stack ok.1 valid (by simp;omega)
    by_cases passed : ex.success = true
    · rw [ite_eq_left passed] at bit
      simp only [price,allowed,compat,passed,ite_true,Bool.true_and,Bool.false_and,Bool.false_or]
      exact Follows.prepend bit (truePath (p:=skip p 16 (pc+4) (ret::xs)) (pc:=pc+4)
        (ret:=ret) (xs:=xs) rfl rfl ok.2 ⟨payload.raw,payload.room,payload.word⟩ valid back width)
    · rw [ite_eq_right passed] at bit
      simp only [price,allowed,Bool.eq_false_iff.mpr passed,Bool.false_and]
      exact ⟨ret::xs,by simp;omega,bit⟩
  | optional t => exact coinPath (pad:=pad) (t:=t) start stack ok payload valid (of_decide_eq_true back) width
  | shared via t =>
    simp only [resumeAt,decide_eq_true_eq] at back
    simp only [layout,Bool.and_eq_true,decide_eq_true_eq] at ok
    let s := (if ex.success then 1 else 0)::pad::ret::xs
    have branch := jump (s:=s) start stack ok.1.1 ok.1.2 (by simp [s];omega)
    exact Follows.prepend branch (coinPath (p:=skip p 11 via s) (pc:=via)
      (pad:=pad) (ret:=ret) (xs:=xs) (t:=t) (ex:=ex)
      rfl rfl ok.2 ⟨payload.raw,payload.room,payload.word⟩ valid back width)

theorem Ack.after (start : p.cpu.pc = pc)
    (stack : p.cpu.stack = (if ex.success then 1 else 0)::mode.rest pad ret xs)
    (ok : mode.check (image p) (EVM.jumpdests (image p)) pc d ret = true)
    (payload : Payload p (data ex)) (width : xs.length ≤ 1019) (j : State) :
    eval j p = mode.settle j p ret xs ex := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨layout,valid⟩,back⟩,deny⟩ := ok
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at deny
  exact (follows (ex:=ex) start stack layout payload valid back width).eval
    ⟨deny.1,deny.2.1,deny.2.2.1,deny.2.2.2⟩ j

/-- All budgets, depth refusal, unsupported descendants, and the actual
    arbitrary-child continuation. No fallthrough when return bytes are malformed. -/
theorem Site.ack (site : Site p target args (mode.rest pad ret xs) off)
    (ok : mode.check (image p) (EVM.jumpdests (image p)) (p.cpu.pc+2) d ret = true) (j : State) :
    eval j p =
      if p.env.gas < fee p target then some ⟨j,.exception,0,p.observations⟩
      else if p.journal.depth+1 > 1024 then
        mode.settle j (declined p target (mode.rest pad ret xs)) ret xs .refused
      else (run (entry p target) (child p target args)).bind
        (fun a => mode.settle j (finish p target args (mode.rest pad ret xs) a) ret xs a.exit) := by
  have room : 32 ≤ (buffer p).length := by
    rw [StaticRead.buffer_length]; exact Nat.le_trans site.room (StaticRead.padded p)
  have width : xs.length ≤ 1019 := by
    have := site.width
    cases mode <;> simp [Ack.rest] at this <;> omega
  rw [site.execute]
  split
  · rfl
  split
  · exact Ack.after (p:=declined p target (mode.rest pad ret xs)) (ex:=.refused) (pad:=pad) (xs:=xs)
      rfl rfl ok ⟨rfl,room,by intro len;contradiction⟩ width j
  cases ran : run (entry p target) (child p target args) with
  | none => rfl
  | some a =>
    have same := image_eq ran (mode.rest pad ret xs)
    rw [←same] at ok
    have enough : 32 ≤ (memory p a.exit).length := by
      rw [StaticRead.memory_length site.room,←StaticRead.buffer_length];exact room
    exact Ack.after (ex:=a.exit) (pad:=pad) (xs:=xs)
      rfl rfl ok ⟨rfl,enough,StaticRead.copied p a.exit⟩ width j

end FormalEVM.World.Execution.AbiCall
