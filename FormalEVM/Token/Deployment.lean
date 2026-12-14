import FormalEVM.EVM.Deployment
import FormalEVM.Token.Creation
import FormalEVM.Token.Receipt

namespace FormalEVM.Token.Creation
open EVM EVM.Deployment DSL.Examples.Token
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

theorem prices : init.length = 806 ∧ code.length = 709 ∧ init.length ≤ 49152 ∧
    validCode code = true ∧ base init = 65792 ∧ deposit code = 141800 := by decide +kernel

def deployGas (sender addr : Nat) (access : AccessList) :=
  let warm := (initial addr access).warm (balanceSlot sender)
  (if warm then 229613 else 231713) + accessFee access

/-- Includes the creation intrinsic, initcode metering, cold or warm slot,
    event, memory expansion, code copy and runtime deposit. A failed deposit
    discards the candidate state and its Transfer event. -/
theorem deployment (sender addr value gas : Nat) (access : AccessList) :
    EVM.Deployment.run init sender addr value gas access =
    if value ≠ 0 then reject gas (65792 + accessFee access) (65812 + accessFee access) []
    else if sender = 0 then
      reject gas (65792 + accessFee access) (65846 + accessFee access) invalidReceiver
    else install gas (65792 + accessFee access) (deployGas sender addr access)
      code (installed sender addr (initial addr access)) := by
  obtain ⟨_,_,small,valid,fee,price⟩ := prices
  split
  next pay =>
    have h := reversion small (attached ⟨[],value⟩ sender addr (initial addr access) pay) gas
    rw [fee,Nat.add_right_comm 65792 (accessFee access) 20] at h
    exact h
  next free =>
    have np : value = 0 := by omega
    split
    next z =>
      subst sender
      have h := reversion small (zero ⟨[],value⟩ addr (initial addr access) np) gas
      rw [fee,Nat.add_right_comm 65792 (accessFee access) 54] at h
      exact h
    next good =>
      have h := success small valid (post := installed sender addr (initial addr access)) rfl
        (accepted ⟨[],value⟩ sender addr (initial addr access) np good rfl) gas
      have total : 65792 + accessFee access + cost sender (initial addr access) + 141800 =
          deployGas sender addr access := by
        unfold cost deployGas
        dsimp only
        split <;> omega
      rw [fee,price,total] at h
      exact h

theorem cold (sender addr gas : Nat) (good : sender ≠ 0) :
    EVM.Deployment.run init sender addr 0 gas [] =
      install gas 65792 231713 code (installed sender addr {}) := by
  rw [deployment,ite_eq_right (not_not_intro rfl),ite_eq_right good]
  rfl

/-- For a well-formed creator and sufficient gas the installed state is
    reachable in the DSL and provides exactly the representation required
    by subsequent runtime receipts on every separated scope. -/
theorem ready (sender addr gas : Nat) (access : AccessList) (keys : Scope)
    (good : sender ≠ 0) (caller : sender < 2^160) (funded : deployGas sender addr access ≤ gas) :
    let entry := initial addr access
    let post := installed sender addr entry
    let logs := [DSL.Effect.log "Transfer" [0,sender,supply]]
    EVM.Deployment.run init sender addr 0 gas access =
        .created code post (deployGas sender addr access) ∧
      DSL.Examples.Token.initializes sender [] {result := .success 0,trace := logs} (deployed sender) ∧
      Reachable (deployed sender) ∧ Trace (env sender addr) entry logs post.logs ∧
      (Represents keys post (deployed sender) ↔ Apart keys (.balance sender)) := by
  have spec : DSL.Examples.Token.initializes sender []
      {result := .success 0,trace := [.log "Transfer" [0,sender,supply]]} (deployed sender) := by
    apply (deploy_iff caller).mpr
    rw [deployPlan,ite_eq_right good]
    exact ⟨rfl,rfl⟩
  refine ⟨?_,spec,.deploy spec,?_,?_⟩
  · have intrinsic : 65792 + accessFee access ≤ gas := by
      unfold deployGas at funded
      dsimp only at funded
      split at funded <;> omega
    rw [deployment,ite_eq_right (not_not_intro rfl),ite_eq_right good,install,
      ite_eq_right (Nat.not_lt_of_ge intrinsic),ite_eq_right (Nat.not_lt_of_ge funded)]
  · have id : transferID = eventTopic "Transfer" := signatures.1
    change Trace (env sender addr) (initial addr access) _
      ((initial addr access).logs ++ [⟨addr,[transferID,0,sender],write 32 supply⟩])
    rw [id]
    exact .event (by decide +kernel)
  · exact forall_congr' fun c => forall_congr' fun _ =>
      cell sender addr (initial addr access) good (fun _ _ => rfl) c

end FormalEVM.Token.Creation
