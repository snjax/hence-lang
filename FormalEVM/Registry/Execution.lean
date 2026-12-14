import FormalEVM.Registry.Paths
import FormalEVM.Registry.Invoke
import FormalEVM.Exchange.Factory

/-! Exact execution at every input and budget. Only a nested setup call
    may be unsupported. A lookup always terminates with a word or exception. -/
namespace FormalEVM.Registry
open World World.Execution
open Proof.Steps (push1)
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

private theorem respond (c : Config) (i : EVM.Input) (tag out : Nat) :
    EVM.Path c.runtime i ⟨155,[tag,out],[]⟩ 16 ⟨162,[0,32],EVM.write 32 out⟩ := by
  refine EVM.Path.first (g:=1) (b:=⟨156,[tag,out],[]⟩) (by rfl') (by simp) ?_
  refine EVM.Path.first (g:=2) (b:=⟨157,[out],[]⟩) (by rfl') (by simp) ?_
  refine EVM.Path.first (g:=2) (b:=⟨158,[0,out],[]⟩) (by rfl') (by simp) ?_
  refine EVM.Path.first (g:=6) (b:=⟨159,[],EVM.write 32 out⟩) ?_ (by simp) ?_
  · have store : EVM.step c.runtime i ⟨158,[0,out],[]⟩ =
        .next 6 ⟨159,[],EVM.put [] 0 (EVM.write 32 out)⟩ := by rfl'
    rw [store]
    simp [EVM.put,EVM.slice,show (EVM.write 32 out).isEmpty = false from rfl]
  refine EVM.Path.first (g:=3) (b:=⟨161,[32],EVM.write 32 out⟩)
    (push1 (by rfl') (by rfl')) (by simp) ?_
  exact EVM.Path.first (g:=2) (by rfl') (by simp) (.refl _)

private theorem reply (c : Config) (i : EVM.Input) (out : Nat) :
    EVM.step c.runtime i ⟨162,[0,32],EVM.write 32 out⟩ = .halt 0 false (EVM.write 32 out) := by
  change EVM.Action.halt (EVM.expand (EVM.write 32 out) 0 32) false
    (EVM.slice (EVM.write 32 out) 0 32) = _
  simp [EVM.expand,EVM.slice,List.take_of_length_le (show (EVM.write 32 out).length ≤ 32 by simp)]

def execute (c : Config) (j : State) (f : Frame) : Option Outcome :=
  let i := Pure.input f
  let pool := c.lookup (arg i)
  if allowed i then
    if EVM.read 4 i.data = 0x06f2bf62 then returned j (start j f) 130 j (EVM.write 32 pool.val)
    else if EVM.read 4 i.data = 0x66d38203 ∧ pool.val ≠ 0 then
      if f.gas < 179 then some ⟨j,.exception,0,[]⟩
      else invoke j (atGas j f pool) pool (f.data.take 36)
    else Gate.rejected j (start j f) 147
  else Gate.rejected j (start j f) 49

variable {c : Config} {j : State} {f : Frame}

theorem correct (valid : c.Valid) (installed : j.ledger.code f.codeAt = c.runtime)
    (ordinary : Calls.precompile f.codeAt = false) :
    run j f = execute c j f := by
  have img : image (start j f) = c.runtime := installed
  have denied : Gate.Deny (image (start j f)) 163 := by rw [img];exact deny c
  rw [run,ordinary,ite_eq_right (by decide : false ≠ true)]
  change eval j (start j f) = _
  unfold execute
  dsimp only
  have gate0 := gate c (Pure.input f)
  by_cases good : allowed (Pure.input f)
  · rw [ite_eq_left good] at gate0 ⊢
    have path0 := gate0.trans (lookupPath c (Pure.input f) valid (arg (Pure.input f)))
    have next := select c (Pure.input f) (c.lookup (arg (Pure.input f))).val
    by_cases hit : EVM.read 4 (Pure.input f).data = 0x06f2bf62
    · rw [ite_eq_left hit] at next ⊢
      have path := (path0.trans next).trans (respond c (Pure.input f) _ _)
      rw [←img] at path
      refine completion (Gate.Linear.pure (p:=start j f) path) ?_ j
      change EVM.step (image (start j f)) (Pure.input f)
        ⟨162,[0,32],EVM.write 32 (c.lookup (arg (Pure.input f))).val⟩ = _
      rw [img];exact reply c (Pure.input f) _
    rw [ite_eq_right hit] at next ⊢
    have check := requireSetup c (Pure.input f) (EVM.read 4 (Pure.input f).data) (c.lookup (arg (Pure.input f))).val
    by_cases ok : EVM.read 4 (Pure.input f).data = 0x66d38203 ∧ (c.lookup (arg (Pure.input f))).val ≠ 0
    · rw [ite_eq_left ok] at check ⊢
      have path := reach (pool:=c.lookup (arg (Pure.input f))) installed good.2.1
        ((path0.trans next).trans check)
      split
      next low => exact path.low low j
      next enough =>
        exact (path.paid (Nat.le_of_not_lt enough) j).trans
          (invoked (p:=atGas j f (c.lookup (arg (Pure.input f)))) (c:=c) installed rfl
            (atGasSite installed good.2.1 (c.lookup (arg (Pure.input f)))) j)
    · rw [ite_eq_right ok] at check ⊢
      have path := (path0.trans next).trans check
      rw [←img] at path
      exact denied.eval (p:=start j f) path (by simp) j
  · rw [ite_eq_right good] at gate0 ⊢
    rw [←img] at gate0
    exact denied.eval (p:=start j f) gate0 (by simp) j

open Exchange.Factory (query)

private theorem readQuery (token : Address) :
    EVM.read 4 (query token) = 0x06f2bf62 ∧
    EVM.read 32 ((query token).drop 4) = token.val := by
  constructor
  · rw [query,Proof.Inline.read_prefix,EVM.read_write,Nat.mod_eq_of_lt (by decide)]
  · rw [show (query token).drop 4 = EVM.write 32 token.val from rfl,EVM.read_write,
      Nat.mod_eq_of_lt (Nat.lt_trans token.isLt (by decide))]

theorem getExchange (valid : c.Valid) (installed : j.ledger.code f.codeAt = c.runtime)
    (ordinary : Calls.precompile f.codeAt = false) (token : Address)
    (data : f.data = query token) (free : f.value = 0) :
    run j f = some (if f.gas < 130 then ⟨j,.exception,0,[]⟩
      else ⟨j,.returned (EVM.write 32 (c.lookup token.val).val),f.gas-130,[]⟩) := by
  have tag : EVM.read 4 (Pure.input f).data = 0x06f2bf62 := by
    rw [show (Pure.input f).data = query token from data,(readQuery token).1]
  have tokenEq : arg (Pure.input f) = token.val := by
    rw [arg,show (Pure.input f).data = query token from data,(readQuery token).2]
  have ok : allowed (Pure.input f) :=
    ⟨free,Nat.le_of_eq ((congrArg List.length data).trans (Exchange.Factory.length _)).symm,
      tokenEq ▸ token.isLt⟩
  rw [correct valid installed ordinary,execute]
  rw [ite_eq_left ok,ite_eq_left tag,tokenEq]
  rfl

end FormalEVM.Registry
