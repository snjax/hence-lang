import FormalEVM.Exchange.AtCall

namespace FormalEVM.Exchange
open World World.Execution
open World.Calls (precompile)
open DSL.Exchange (Direction Exact)
set_option maxRecDepth 16000
set_option maxHeartbeats 55000
attribute [local irreducible] amount landing EVM.read Token.arg Balance.entry Balance.child

variable {j : State} {f : Frame} {s : DSL.State} {d : Direction} {t : Exact} {target : Address}
theorem fromEntry (h : precompile f.codeAt = false) :
    run j f = eval j (start j f) := by
  have startGas : (start j f).env.gas = f.gas := rfl
  have ignore (x : Option Outcome) :
      (if precompile f.codeAt then none else x) = x :=
    ite_eq_right (by simp [h])
  exact (ignore (drive j (f.gas+1) (start j f))).trans
    (congrArg (fun n => drive j (n+1) (start j f)) startGas.symm)

theorem stagedContext (j : State) (f : Frame) (g n r : Nat) :
    let p := staged j f g n r
    Execution.image p = j.ledger.code f.codeAt ∧ p.cpu.pc = 939 ∧ p.env.owner = f.owner ∧
    p.observations = [] ∧ p.env.gas = g ∧ p.journal.depth = j.depth :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem preparedContext (j : State) (f : Frame) (r : Nat) :
    let p := prepared j f r
    Execution.image p = j.ledger.code f.codeAt ∧ p.cpu.pc = 939 ∧ p.env.owner = f.owner ∧
    p.observations = [] ∧ p.env.gas = f.gas - preparationCost j f ∧ p.journal.depth = j.depth :=
  stagedContext j f (f.gas - preparationCost j f) (Token.arg (Pure.input f) 4) r

attribute [local irreducible] prepared AtCall eval preparationCost

theorem live (native : precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code)
    (slot : (project j f.owner).current 0 = target.val)
    (ok : Decodes (quoteMethod d t) (Pure.input f)) (eth : j.ledger.balance f.owner < EVM.modulus)
    (clean : DSL.Ambient.Clean s) (v : DSL.Exchange.Valid s) (pos : amount f ≠ 0) :
    Live j f s d t target := by
  have eq : run j f = eval j (start j f) := fromEntry native
  have raw : Token.arg (Pure.input f) 4 ≠ 0 := by unfold amount at pos; exact pos
  rw [prepare img ok raw] at eq
  unfold Live
  split
  next low => rw [ite_eq_left low] at eq; exact eq
  next paid =>
    rw [ite_eq_right paid] at eq
    have site : Balance.Site (prepared j f (landing d t)) target [amount f,landing d t] := by
      unfold amount
      exact preparedSite img slot (landing d t)
    obtain ⟨pic,pc,own,obs,_,_⟩ := preparedContext j f (landing d t)
    exact atCall (j:=j) (f:=f) (s:=s) (d:=d) (t:=t) (p:=prepared j f (landing d t)) (target:=target)
      (pic.trans img) pc site eq (initialLedger j f (landing d t)) own ok eth clean v pos obs
end FormalEVM.Exchange
