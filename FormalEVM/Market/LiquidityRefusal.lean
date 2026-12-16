import FormalEVM.Market.LiquidityReturn

/-! Relate the pre-interaction checks extracted from the source to the
    decisions made after reading the live supply, factory and token. -/
namespace FormalEVM.Market.Replay
open World World.Execution IR IR.Auto DSL.Exchange.Full
open ServiceReplay (BranchGuard RejectedAt)
open ServiceLiquidityEntry (Method Branch)
open DSL.Exchange.Full.Liquidity (frame Term.Floor)
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
attribute [local irreducible] run project EVM.read

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {j : State} {f : Frame} {live : LP.Scope} {s : DSL.State} {p : DSL.Service.Program} {m : Method}

private theorem passed_cons {c : DSL.Context} {x : List (DSL.Expr × Bool) × DSL.Expr}
    {xs : BranchGuard.Checks} :
    BranchGuard.Passed (x::xs) c ↔
      (DSL.Service.Conjunction.follows c x.1 → x.2.eval {c with responses := []} = some 1) ∧
      BranchGuard.Passed xs c := by
  simp [BranchGuard.Passed]

private theorem passed_nil {c : DSL.Context} : BranchGuard.Passed [] c ↔ True := by
  simp [BranchGuard.Passed]

private theorem sourceGuards
    (rep : Exchange.Represents live (project j f.owner) s)
    (pay : m = .burn → f.value = 0)
    (ok : BranchGuard.Passed (w.lpChecks m) (frame (Exchange.ambient j f) s f.sender.val
      (ServiceRoute.values (Pure.input f).data 4 (m.endpoint w.issueName w.burnName).types.length)
      f.readOnly)) :
    LPGuards w.floor.minimum j f s (m.branch (project j f.owner)) := by
  let u := fun k => Token.arg (Pure.input f) (4+32*k)
  let a := Exchange.ambient j f
  cases m with
  | issue =>
    change BranchGuard.Passed _ (frame a s f.sender.val [u 0,u 1,u 2] f.readOnly) at ok
    repeat erw [passed_cons] at ok
    erw [passed_nil] at ok
    simp [Liquidity.Term.shares,Liquidity.Term.value,Liquidity.Term.asset,DSL.Service.Conjunction.follows,frame,DSL.Expr.eval,DSL.Ambient.inject] at ok
    obtain ⟨time,tokens,paid,more,factory,asset,floor⟩ := ok
    simp only [Method.branch,rep.lp.total]
    split <;> rename_i supply
    · have min := (w.floor.accepts _ (by exact Nat.pos_of_ne_zero paid)).mp (floor supply)
      exact ⟨supply,time,Nat.pos_of_ne_zero tokens,Nat.pos_of_ne_zero paid,
        factory supply,asset supply,min⟩
    · exact ⟨Nat.pos_of_ne_zero supply,time,Nat.pos_of_ne_zero tokens,Nat.pos_of_ne_zero paid,
        Nat.pos_of_ne_zero (more supply)⟩
  | burn =>
    change BranchGuard.Passed _ (frame a s f.sender.val [u 0,u 1,u 2,u 3] f.readOnly) at ok
    repeat erw [passed_cons] at ok
    erw [passed_nil] at ok
    simp [Liquidity.Term.shares,DSL.Service.Conjunction.follows,frame,DSL.Expr.eval,DSL.Ambient.inject] at ok
    exact ⟨pay rfl,Nat.pos_of_ne_zero ok.1,ok.2.1,Nat.pos_of_ne_zero ok.2.2.1,
      Nat.pos_of_ne_zero ok.2.2.2.1,Nat.pos_of_ne_zero ok.2.2.2.2⟩

/-- Admission failure on the actual supply branch. No assumption about a
    completed call, budget, caller-provided replies or external code. -/
theorem Checked.liquidityRefused
    (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p)
    (selected : Chosen p (Pure.input f) (m.endpoint w.issueName w.burnName))
    (img : j.ledger.code f.codeAt = body) (native : World.Calls.precompile f.codeAt = false)
    (rep : Exchange.Represents live (project j f.owner) s)
    (bad : ¬LPGuards w.floor.minimum j f s (m.branch (project j f.owner))) :
    RejectedAt p j f s := by
  obtain ⟨g,mem,matched,time,step⟩ :=
    (h.lpPaths.resolve h.views.decoding h.lpSource src m).2 j f img native selected.hit
  have evm := ServiceLiquidityEntry.Resolved.refused step fun ok => by
    apply bad
    apply AdmittedLP.guards (actions := actions) _ rep
    cases m <;> simp only [Method.branch] at ok ⊢
    · split at ok <;> simp_all only [↓reduceIte] <;>
        exact ⟨h.lpGuards,p,src,h.lpSource,g,mem,matched,time,ok⟩
    · exact ⟨h.lpGuards,p,src,h.lpSource,g,mem,matched,time,ok⟩
  have key := selected.decodedWords
  by_cases pay : m = .burn → f.value = 0
  · apply BranchGuard.reject (xs := w.lpChecks m) h.lpLinked src (h.program src).1 _ key evm
    · exact fun yes => bad (sourceGuards rep pay yes)
    · cases m
      · exact List.subset_append_left _ _
      · exact List.subset_append_right _ _
  · cases m with
    | issue => exact absurd (by simp) pay
    | burn =>
      have gate := of_decide_eq_true (Bool.and_eq_true_iff.mp matched).1
      have closed := (of_decide_eq_true h.lpGuards).2.2.2.2.1 g mem gate.1
      apply ServiceReplay.Rejected.atState (h.safety.abi src img native _)
      rw [ServiceReplay.denied,key]
      exact ⟨gate.2.2.2.symm.trans closed,fun zero => pay fun _ => zero⟩

end FormalEVM.Market.Replay
