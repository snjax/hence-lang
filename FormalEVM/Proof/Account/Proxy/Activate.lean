import FormalEVM.Proof.Account.Proxy.Admin
import FormalEVM.Proof.Account.Proxy.Forward

namespace FormalEVM.Proof.Account.Proxy
open World World.Execution
set_option maxRecDepth 8000

def adminFee (j : State) (f : Frame) := upgradeFee (project j f.owner) (context j f)
def adminNeed (j : State) (f : Frame) := 68 + max 2301 (adminFee j f)

def upgraded (j : State) (f : Frame) :=
  patch j f.owner ((project j f.owner).store (context j f) tag 1)

def adminReceipt (d : Config) (j : State) (f : Frame) : Outcome :=
  if d.admin.val = f.sender.val ∧ f.value = 0 then
    if f.readOnly = true ∨ f.gas < adminNeed j f then ⟨j,.exception,0,[]⟩
    else ⟨upgraded j f,.returned [],f.gas-(68+adminFee j f),[]⟩
  else if f.gas < 65 then ⟨j,.exception,0,[]⟩ else ⟨j,.reverted [],f.gas-65,[]⟩

variable {d : Config} {old fresh : Bytes} {slot : String} {c c' : DSL.Contract}
    {j : State} {z : Snapshot} {f : Frame}

theorem adminRun (native : Calls.precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = d.runtime) (hit : EVM.read 4 f.data = selector) :
    Execution.run j f = some (adminReceipt d j f) := by
  have exec := upgradeRun d (Pure.input f) (context j f) (project j f.owner) hit f.gas
  rw [← installed] at exec
  refine (of_storage native exec ?_).1
  by_cases allowed : d.admin.val = f.sender.val ∧ f.value = 0
  · by_cases deny : f.readOnly = true ∨ f.gas < 68 +
        max 2301 (upgradeFee (project j f.owner) (context j f))
    all_goals
      simp only [context] at deny
      simp only [adminReceipt,adminNeed,adminFee,observe,Pure.input,context,allowed,deny,true_and,
        ↓reduceIte,patch_project]
      rfl
  · by_cases low : f.gas < 65 <;>
      simp only [adminReceipt,observe,Pure.input,context,allowed,low,↓reduceIte,patch_project] <;> rfl

theorem Ready.activate (r : Ready d f.owner old fresh slot j z)
    (hit : EVM.read 4 f.data = selector) :
    Resolved d old fresh slot c c' j z f (adminReceipt d j f) := by
  unfold adminReceipt
  split
  next auth =>
    split
    · exact ⟨z,.failure (.inl rfl) rfl rfl,r⟩
    next funded =>
      have rw : f.readOnly = false := Bool.eq_false_iff.mpr (fun h => funded (.inl h))
      let next : Snapshot := ⟨true,z.book⟩
      let st := (project j f.owner).store (context j f) tag 1
      refine ⟨next,.upgrade ⟨hit,full hit,Fin.ext auth.1.symm,auth.2,rw⟩ rfl ?_ rfl,
        r.publish (t := next) st (EVM.Storage.State.store_at _ _ _ _) ?_⟩
      · intro addr k guard
        change (if addr = f.owner then st.current else j.ledger.state.current addr) k = _
        by_cases same : addr = f.owner
        · rw [ite_eq_left same,same]
          exact EVM.Storage.State.store_other _ _ (guard.resolve_left (not_not_intro same))
        · rw [ite_eq_right same]
      · intro k hk
        have far := Nat.ne_of_lt (Nat.lt_trans hk reserved)
        rw [show st.current k = (project j f.owner).current k from
          EVM.Storage.State.store_other _ _ far]
        exact r.rep k hk
  split
  · exact ⟨z,.failure (.inl rfl) rfl rfl,r⟩
  · exact ⟨z,.failure (.inr rfl) rfl rfl,r⟩

theorem activate_iff (d : Config) (j : State) (f : Frame)
    (hit : EVM.read 4 f.data = selector) :
    (adminReceipt d j f).exit.success = true ↔ MayUpgrade d f ∧ adminNeed j f ≤ f.gas := by
  have len := full hit
  simp only [adminReceipt,MayUpgrade,hit,len,true_and]
  split
  next yes =>
    have eq := Fin.ext yes.1.symm
    split
    next bad =>
      rcases bad with b|b
      · simp [Exit.success,b]
      · simp [Exit.success,Nat.not_le_of_lt b]
    next good =>
      have readable : f.readOnly = false := Bool.eq_false_iff.mpr (fun h => good (.inl h))
      have enough : adminNeed j f ≤ f.gas := Nat.le_of_not_gt (fun h => good (.inr h))
      simp [Exit.success,readable,eq,yes.2,enough]
  next no =>
    have forbid : ¬(f.sender = d.admin ∧ f.value = 0 ∧ f.readOnly = false) :=
      fun h => no ⟨congrArg Fin.val h.1.symm,h.2.1⟩
    split <;> simp only [Exit.success,Bool.false_eq_true,forbid,false_and]

end FormalEVM.Proof.Account.Proxy
