import FormalEVM.World.ExecutionOps
import FormalEVM.IR.Auto.Remote.Local.Check
import FormalEVM.IR.Auto.Remote.Catalog

namespace FormalEVM.IR.Auto.FrameProof.Remote.Local
open EVM
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

private def Matches (a : Option Nat) (v : Nat) : Prop :=
  ∀ x, a = some x → x = v

private theorem anyWord {v : Nat} : Matches none v := by simp [Matches]
private theorem literal {v : Nat} : Matches (some v) v := by simp [Matches]

private inductive Shape : Stack → List Nat → Prop
  | nil : Shape [] []
  | cons {a x s xs} (head : Matches a x) (tail : Shape s xs) : Shape (a::s) (x::xs)

private theorem Shape.length {a xs} (h : Shape a xs) : a.length = xs.length := by
  induction h <;> simp_all

private theorem Shape.any (xs : List Nat) : Shape (List.replicate xs.length none) xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => simp only [List.length_cons,List.replicate_succ]; exact .cons anyWord ih

private theorem Shape.drop {a xs} (h : Shape a xs) (n : Nat) :
    Shape (a.drop n) (xs.drop n) := by
  induction n generalizing a xs with
  | zero => exact h
  | succ n ih => cases h with
    | nil => simp; exact .nil
    | cons _ tail => exact ih tail

private theorem Shape.uncons {a s xs} (h : Shape (a::s) xs) :
    ∃ x t, xs = x::t ∧ Matches a x ∧ Shape s t := by
  cases h with | cons head tail => exact ⟨_,_,rfl,head,tail⟩

private theorem shift_ok {x y i w} (hx : Matches x i) (hy : Matches y w) :
    Matches (shift x y) (if i < 256 then (w <<< i)%modulus else 0) := by
  cases x <;> cases y <;> try exact anyWord
  rw [← hx _ rfl, ← hy _ rfl]
  exact literal

private theorem bytes_ok {y w} (k : Option Nat → Bool) (ok : bytes y k = true)
    (hy : Matches y w) (i : Nat) : ∃ a, k a = true ∧ Matches a (byteAt i w) := by
  cases y with
  | none => exact ⟨none,ok,anyWord⟩
  | some v =>
    rw [← hy _ rfl]
    unfold bytes at ok
    simp only [List.all_eq_true,List.mem_range] at ok
    by_cases h : i < 32
    · exact ⟨_,ok i (by omega),literal⟩
    · refine ⟨_,ok 32 (by decide),?_⟩
      simp [Matches,byteAt,h]

private def Good (next : Check) : Storage.Action → Prop
  | .next g _ b _ => 0 < g ∧ ∃ s, next b.pc s = true ∧ Shape s b.stack
  | .unsupported => False
  | _ => True

private theorem pure_range {c : Bytes} {pc op : Nat} (i : Input) (m : Bytes)
    (xs : List Nat) (hop : (c[pc]?.getD 0).toNat = op) (bound : 0x60 ≤ op ∧ op ≤ 0xa4) :
    EVM.step c i ⟨pc,xs,m⟩ =
    if 0 < width op then
      .next 3 ⟨pc+1+width op,read (width op) (c.drop (pc+1))::xs,m⟩
    else if 0x80 ≤ op ∧ op ≤ 0x8f then
      match xs[op-0x80]? with
      | some x => .next 3 ⟨pc+1,x::xs,m⟩
      | none => .exception
    else if 0x90 ≤ op ∧ op ≤ 0x9f then
      match xs, xs[op-0x8f]? with
      | x::_, some y => .next 3 ⟨pc+1,(xs.set 0 y).set (op-0x8f) x,m⟩
      | _, _ => .exception
    else .unsupported := by
  unfold EVM.step
  dsimp only
  rw [hop]
  have outside : fixedOpcode op = false := by
    unfold fixedOpcode
    split <;> first | omega | rfl
  split <;> first | omega | (rw [outside]; rfl)

private theorem range_ok {c : Bytes} {pc op : Nat} {a : Stack} {xs : List Nat}
    (i : Input) (e : Storage.Env) (m : Bytes) (s : Storage.State) (next : Check)
    (hop : (c[pc]?.getD 0).toNat = op)
    (ok : inspectRange c pc op a next = true) (shape : Shape a xs) :
    Good next (Storage.step c i e ⟨pc,xs,m⟩ s) := by
  unfold inspectRange at ok
  dsimp only at ok
  have bound : 0x60 ≤ op ∧ op ≤ 0xa4 := by
    split at ok
    next pos => unfold width at pos; split at pos <;> omega
    · repeat' first | split at ok | contradiction | omega
  rw [Storage.step, pure_range i m xs hop bound]
  dsimp only
  rw [hop]
  split at ok
  next push =>
    rw [ite_eq_left push]
    exact ⟨by decide,_,ok,.cons literal shape⟩
  next noPush =>
    rw [ite_eq_right noPush]
    split at ok
    next dup =>
      rw [ite_eq_left dup]
      cases xs[op-0x80]?
      · exact True.intro
      · exact ⟨by decide,_,ok,.cons anyWord shape⟩
    next noDup =>
      rw [ite_eq_right noDup]
      split at ok
      next swap =>
        rw [ite_eq_left swap]
        cases xs with
        | nil => exact True.intro
        | cons x t =>
          cases (x::t)[op-0x8f]? with
          | none => exact True.intro
          | some y =>
            refine ⟨by decide,_,ok,?_⟩
            rw [shape.length]
            simpa only [List.length_set] using Shape.any (((x::t).set 0 y).set (op-0x8f) x)
      next noSwap =>
        rw [ite_eq_right noSwap]
        split at ok
        next log =>
          change Good _ (Storage.extra op e _ s)
          unfold Storage.extra
          dsimp only
          split <;> try omega
          rw [ite_eq_left log]
          split
          · split
            · exact True.intro
            · refine ⟨by omega,_,ok,?_⟩
              simpa only [Nat.add_comm 2,← List.drop_drop,List.drop_succ_cons,List.drop_zero] using
                shape.drop (2 + (op-0xa0))
          · exact True.intro
        · contradiction

private def lift (s : Storage.State) (extra : Storage.Action) : EVM.Action → Storage.Action
  | .next g b => .next g 0 b s
  | .halt g r d => .halt g r d
  | .exception => .exception
  | .unsupported => extra

private theorem checkedStep {c : Bytes} {pc : Nat} {a : Stack} {xs : List Nat}
    (i : Input) (e : Storage.Env) (m : Bytes) (s : Storage.State) (next : Check)
    (ok : inspect c pc (c[pc]?.getD 0).toNat a next = true) (shape : Shape a xs) :
    Good next (Storage.step c i e ⟨pc,xs,m⟩ s) := by
  generalize hop : (c[pc]?.getD 0).toNat = op at ok
  unfold inspect at ok
  dsimp only at ok
  split at ok
  case h_39 => exact range_ok i e m s next hop ok shape
  all_goals try
    obtain ⟨x,t,rfl,hx,h1⟩ := Shape.uncons shape
    try
      obtain ⟨y,u,rfl,hy,h2⟩ := Shape.uncons h1
      try obtain ⟨z,v,rfl,hz,h3⟩ := Shape.uncons h2
  all_goals
    unfold Storage.step EVM.step
    dsimp only
    rw [hop]
  case h_23 =>
    obtain ⟨_,path,matchByte⟩ := bytes_ok _ ok hy x
    exact ⟨by decide,_,path,.cons matchByte h2⟩
  case h_24 => exact ⟨by decide,_,ok,.cons (shift_ok hx hy) h2⟩
  case h_35 =>
    change Good next (lift s _ (if x ∈ jumpdests c then .next 8 ⟨x,t,m⟩ else .exception))
    rw [← hx _ rfl]
    split at ok
    next h => rw [ite_eq_left h]; exact ⟨by decide,_,ok,h1⟩
    next h => rw [ite_eq_right h]; exact True.intro
  case h_36 =>
    have pair := Bool.and_eq_true _ _ |>.mp ok
    change Good next (lift s _ (if y = 0 then .next 10 ⟨pc+1,u,m⟩ else
      if x ∈ jumpdests c then .next 10 ⟨x,u,m⟩ else .exception))
    rw [← hx _ rfl]
    split
    · exact ⟨by decide,_,pair.1,h2⟩
    · split
      · exact ⟨by decide,_,pair.2,h2⟩
      · exact True.intro
  case h_34 =>
    change Good _ (if e.static then _ else _)
    split
    · exact True.intro
    · refine ⟨?_,_,ok,h2⟩
      simp only [Storage.sstoreCost]
      repeat' first | split | decide
  all_goals first
    | exact True.intro
    | refine ⟨?_,_,ok,?_⟩
  all_goals first
    | exact .cons anyWord h3
    | exact .cons anyWord h2
    | exact .cons anyWord h1
    | exact .cons anyWord shape
    | exact .cons literal shape
    | assumption
    | decide
    | omega
    | (simp only [Storage.sloadCost]; split <;> decide)

private theorem drive_ok {c : Bytes} {i : Input} {e : Storage.Env} {entry : Storage.State}
    {k fuel gas : Nat} {a : Stack} {f : Frame} {s : Storage.State}
    (ok : analyze c k f.pc a = true) (shape : Shape a f.stack) (budget : gas < fuel) :
    (Storage.drive c i e entry fuel gas f s).1 ≠ .unsupported := by
  induction k generalizing fuel gas a f s with
  | zero => simp [analyze] at ok
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases f with
      | mk pc xs m =>
        have progress := checkedStep i e m s (analyze c k) ok shape
        rw [Storage.drive]
        cases h : Storage.step c i e ⟨pc,xs,m⟩ s <;> rw [h] at progress
        · obtain ⟨pos,b,hb,sh⟩ := progress
          dsimp only
          split
          · simp
          · exact ih hb sh (by omega)
        · dsimp only; split <;> simp
        · simp
        · exact False.elim progress

/-- Once a certified dispatcher reaches an entry, analyze its tail with an
unknown value for every stack word. Out of gas in the prefix also terminates
with a modeled result. The dispatcher need not share a layout with the tail. -/
theorem afterPrefix {c : Bytes} {i : Input} {e : Storage.Env} {s : Storage.State}
    {cost limit gas : Nat} {f : Frame} (path : Path c i {} cost f)
    (ok : analyze c limit f.pc (List.replicate f.stack.length none) = true) :
    (Storage.run c i e gas s).1 ≠ .unsupported := by
  suffices safe : ∀ {a cost fuel gas}, Path c i a cost f → gas < fuel →
      (Storage.drive c i e s fuel gas a s).1 ≠ .unsupported from
    safe path (Nat.lt_succ_self _)
  clear path
  intro a cost fuel g p
  induction p generalizing fuel g with
  | refl => exact drive_ok ok (Shape.any _)
  | cons h bounds _ ih =>
    intro budget
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [Storage.drive,Storage.step_next h]
      dsimp only
      split
      · simp
      · exact ih ok (by omega)

section
open World.Execution

/-- A successful check either terminates in this frame or continues on the
same image, with strictly less gas. In particular it never enters a child. -/
private def Progress (p : Process) (next : Check) : World.Execution.Action → Prop
  | .next q => q.env.gas < p.env.gas ∧ image q = image p ∧
      ∃ s, next q.cpu.pc s = true ∧ Shape s q.cpu.stack
  | .halt .. => True
  | _ => False

private theorem advance_ok {p : Process} {next : Check} {g guard : Nat} {b : EVM.Frame}
    {j : State} (same : j.ledger.code = p.journal.ledger.code) (pos : 0 < g)
    (tail : ∃ s, next b.pc s = true ∧ Shape s b.stack) :
    Progress p next (advance p g guard b j) := by
  unfold advance
  split
  · exact True.intro
  · exact ⟨show p.env.gas - g < p.env.gas by omega, congrFun same p.env.codeAt, tail⟩

private theorem ordinary {p : Process} {a : Stack} {next : Check}
    (ok : inspect (image p) p.cpu.pc (opcode p) a next = true)
    (shape : Shape a p.cpu.stack) : Progress p next (World.Execution.step p) := by
  have h := checkedStep (pc := p.cpu.pc) (c := image p)
    (World.Pure.input p.env) (context p.journal p.env) p.cpu.memory
    (project p.journal p.env.owner) next ok shape
  change Good next (Storage.step _ _ _ p.cpu _) at h
  rw [World.Execution.step]
  cases e : Storage.step (image p) (World.Pure.input p.env) (context p.journal p.env)
      p.cpu (project p.journal p.env.owner) <;> rw [e] at h
  · exact advance_ok rfl h.1 h.2
  · dsimp only; split <;> exact True.intro
  · exact True.intro
  · exact False.elim h

private theorem checkedWorld {p : Process} {a : Stack} {next : Check}
    (ok : inspectWorld (image p) p.cpu.pc (opcode p) a next = true)
    (shape : Shape a p.cpu.stack) : Progress p next (World.Execution.step p) := by
  generalize op : opcode p = inst at ok
  unfold inspectWorld at ok
  split at ok
  · split at ok
    · obtain ⟨_,_,arg,_,tail⟩ := Shape.uncons shape
      rw [step_tload op arg]
      exact advance_ok rfl (by decide) ⟨_,ok,.cons anyWord tail⟩
    · contradiction
  · split at ok
    · obtain ⟨_,_,arg,_,tail⟩ := Shape.uncons shape
      obtain ⟨_,_,rfl,_,tail⟩ := Shape.uncons tail
      cases ro : p.env.readOnly
      · rw [step_tstore op arg ro]
        exact advance_ok rfl (by decide) ⟨_,ok,tail⟩
      · rw [step_tstore_static op arg ro]
        exact True.intro
    · contradiction
  · rw [step_address op]
    exact advance_ok rfl (by decide) ⟨_,ok,.cons anyWord shape⟩
  · rw [step_returndatasize op]
    exact advance_ok rfl (by decide) ⟨_,ok,.cons anyWord shape⟩
  · rw [step_timestamp op]
    exact advance_ok rfl (by decide) ⟨_,ok,.cons anyWord shape⟩
  · rw [step_selfbalance op]
    exact advance_ok rfl (by decide) ⟨_,ok,.cons anyWord shape⟩
  · rw [step_gas op]
    exact advance_ok rfl (by decide) ⟨_,ok,.cons anyWord shape⟩
  · rw [← op] at ok
    exact ordinary ok shape

private theorem explored {p : Process} {j : State} {a : Stack} {k fuel : Nat}
    (ok : explore (image p) k p.cpu.pc a = true) (shape : Shape a p.cpu.stack)
    (budget : p.env.gas < fuel) : ∃ o, World.Execution.drive j fuel p = some o := by
  induction k generalizing fuel p a with
  | zero => simp [explore] at ok
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have h := checkedWorld (p := p) (next := explore (image p) k) ok shape
      rw [World.Execution.drive]
      cases e : World.Execution.step p <;> rw [e] at h
      · obtain ⟨less,same,_,path,sh⟩ := h
        rw [← same] at path
        exact ih path sh (by omega)
      · exact False.elim h
      · exact ⟨_,rfl⟩
      · exact False.elim h

/-- Any entry into a local tail can reuse the check independently of how
the current frame reached it, including after a call or an active lock. -/
theorem afterFrame {p : Process} {j : State} {k : Nat}
    (ok : explore (image p) k p.cpu.pc (List.replicate p.cpu.stack.length none) = true) :
    ∃ o, eval j p = some o :=
  explored ok (Shape.any _) (Nat.lt_succ_self _)

/-- A successful finite check covers every input, state, static mode and gas.
It says nothing about which values the peer returns or which calls succeed. -/
theorem totalImage {c : Bytes} {limit : Nat} (h : check c limit = true) :
    TotalImage c := by
  intro images addr native installed j f img called _ _
  rw [World.Execution.run, ite_eq_right (by rw [called,native]; decide)]
  apply afterFrame (p := start j f) (k := limit)
  change check (j.ledger.code f.codeAt) limit = true
  rw [img,called,installed]
  exact h

end

/-- Check each catalog entry once. Reserved or out-of-range peer addresses
are rejected even if their code happens to match a supported image. -/
def accepts (images : Images) (codes : List Bytes) (ns : List Nat) (limit := 256) : Bool :=
  registered images codes ns && codes.all fun code => check code limit

theorem validate {images : Images} {codes : List Bytes} {ns : List Nat} {limit : Nat}
    (ok : accepts images codes ns limit = true) : RegistryOn images ns := by
  obtain ⟨installed,available⟩ := (Bool.and_eq_true _ _).mp ok
  exact Catalog.checked
    (fun code h => totalImage (List.all_eq_true.mp available code h)) installed

end FormalEVM.IR.Auto.FrameProof.Remote.Local
