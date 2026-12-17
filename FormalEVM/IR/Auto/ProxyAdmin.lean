import FormalEVM.IR.Region.Steps
import FormalEVM.IR.Auto.ProxyGate
import FormalEVM.Proof.Account.Proxy.Activate
import FormalEVM.World.GatedStorage

/-! Replay the linked upgrade branch for arbitrary addresses and both proxy
    modes. The gate leaves the journal intact and consumes exactly 115 gas. -/
namespace FormalEVM.Proof.Account.Proxy
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

section
open EVM
-- BEGIN scripts/proxy_admin.py
private theorem adminGuard (d : Config) (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain d.gatedRuntime i e ⟨88,[],[]⟩ s 30
      ⟨if (i.value ||| flag (flag ((read 20 (d.gatedRuntime.drop 91)) = e.caller) = 0)) = 0 then 118 else 84,[],[]⟩ s := by
  refine Storage.first (g := 1) (b := ⟨89,[],[]⟩) (t := s)
    (IR.Region.op5b rfl) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨90,[e.caller],[]⟩) (t := s)
    (IR.Region.op33 rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨111,[(read 20 (d.gatedRuntime.drop 91)),e.caller],[]⟩) (t := s)
    (Storage.step_next (IR.Checked.pushWide (n := 20) (by decide) rfl rfl)) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨112,[flag ((read 20 (d.gatedRuntime.drop 91)) = e.caller)],[]⟩) (t := s)
    (IR.Region.op14 rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨113,[flag (flag ((read 20 (d.gatedRuntime.drop 91)) = e.caller) = 0)],[]⟩) (t := s)
    (IR.Region.op15 rfl) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨114,[i.value,flag (flag ((read 20 (d.gatedRuntime.drop 91)) = e.caller) = 0)],[]⟩) (t := s)
    (IR.Region.op34 rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨115,[(i.value ||| flag (flag ((read 20 (d.gatedRuntime.drop 91)) = e.caller) = 0))],[]⟩) (t := s)
    (IR.Region.op17 rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨117,[84,(i.value ||| flag (flag ((read 20 (d.gatedRuntime.drop 91)) = e.caller) = 0))],[]⟩) (t := s)
    (Storage.step_next (Steps.push1 rfl rfl)) (by simp) ?_
  refine Storage.first (g := 10) (b := ⟨if (i.value ||| flag (flag ((read 20 (d.gatedRuntime.drop 91)) = e.caller) = 0)) = 0 then 118 else 84,[],[]⟩) (t := s)
    (Storage.branchWord rfl (by rw [d.gatedJumps]; split <;> decide)) (by simp) ?_
  exact Storage.Path.refl _ _

private theorem adminKey (d : Config) (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain d.gatedRuntime i e ⟨118,[],[]⟩ s 8
      ⟨122,[(modulus - 1 - 0),1],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨120,[1],[]⟩) (t := s)
    (Storage.step_next (Steps.push1 rfl rfl)) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨121,[0,1],[]⟩) (t := s)
    (IR.Region.op5f rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨122,[(modulus - 1 - 0),1],[]⟩) (t := s)
    (IR.Region.op19 rfl) (by simp) ?_
  exact Storage.Path.refl _ _
-- END scripts/proxy_admin.py

/-- After the gate, the storage machine agrees with the original administrator
    entry, including the stipend threshold of a warm or repeated SSTORE. -/
private theorem sameAdmin (d : Config) (i : Input) (e : Storage.Env) (s : Storage.State)
    (hit : read 4 i.data = Proxy.selector) (gas : Nat) :
    Storage.drive d.gatedRuntime i e s (gas+1) gas ⟨5,[],[]⟩ s =
      Storage.run d.runtime i e gas s := by
  have p := Storage.join (Storage.Path.ofPure (gatedAdmin d i hit)) (adminGuard d i e s)
  have zero : (i.value ||| flag (flag (d.admin.val = e.caller) = 0)) = 0 ↔
      d.admin.val = e.caller ∧ i.value = 0 := by
    rw [Nat.or_eq_zero_iff]
    by_cases h : d.admin.val = e.caller <;> simp [flag,h]
  simp only [d.gatedAdmin,zero] at p
  rw [upgradeRun d i e s hit]
  by_cases ok : d.admin.val = e.caller ∧ i.value = 0
  · rw [ite_eq_left ok] at p ⊢
    have q : Storage.Plain d.gatedRuntime i e ⟨5,[],[]⟩ s 68 ⟨122,[tag,1],[]⟩ s :=
      Storage.join p (adminKey d i e s)
    cases w : e.static
    · have save := q.trans (Storage.writeStep rfl w (by simp))
      have stop : Storage.step d.gatedRuntime i e ⟨123,[],[]⟩ (s.store e tag 1) =
          .halt 0 false [] :=
        Storage.step_halt (by simp only [EVM.step,show (d.gatedRuntime[123]?.getD 0).toNat = 0 from rfl] <;> rfl)
      rw [save.terminal stop (Nat.lt_succ_self _),Nat.add_zero (68 + Storage.writePrice s e tag 1),
        Nat.max_eq_left save.cost_le_need,Nat.max_eq_right (Nat.le_add_right _ _)]
      simp only [Bool.false_eq_true,false_or]
      rfl
    · rw [ite_eq_left (.inl rfl)]
      exact (IR.ReachedFrom.start q (Nat.le_refl _)).staticWrite rfl w gas
  · rw [ite_eq_right ok] at p ⊢
    have q := Storage.join p (Storage.Path.ofPure (d.gate.deny.path i [] [] (by simp)))
    have stop : Storage.step d.gatedRuntime i e ⟨87,[0,0],[]⟩ s = .halt 0 true [] :=
      Storage.step_halt (by simp only [EVM.step,show (d.gatedRuntime[87]?.getD 0).toNat = 253 from rfl] <;> rfl)
    rw [q.terminal stop (Nat.lt_succ_self _),Nat.add_zero,Nat.max_self]
    rfl
end

open World World.Execution

def gatedAdminReceipt (d : Config) (j : State) (f : Frame) :=
  adminReceipt d j {f with gas := f.gas - 115}

def gatedAdminNeed (j : State) (f : Frame) := 115 + adminNeed j f

theorem gated_activate_iff (d : Config) (j : State) (f : Frame)
    (hit : EVM.read 4 f.data = selector) :
    (gatedAdminReceipt d j f).exit.success = true ↔ MayUpgrade d f ∧ gatedAdminNeed j f ≤ f.gas := by
  rw [gatedAdminReceipt,activate_iff d j {f with gas := f.gas - 115} hit]
  change (MayUpgrade d f ∧ adminNeed j f ≤ f.gas - 115) ↔ _
  apply and_congr Iff.rfl
  unfold gatedAdminNeed adminNeed
  omega

attribute [local irreducible] EVM.Storage.run EVM.Storage.drive

theorem gatedAdminRun {d : Config} {j : State} {f : Frame}
    (native : Calls.precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = d.gatedRuntime)
    (free : j.ledger.state.transient f.owner 0 = 0) (hit : EVM.read 4 f.data = selector) :
    Execution.run j f = some (gatedAdminReceipt d j f) := by
  have gate := d.gate
  rw [← installed] at gate
  rw [gate.run_open native free,gatedAdminReceipt]
  split
  next low =>
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt low),adminReceipt]
    split
    · rw [ite_eq_left (.inr (by change 0 < adminNeed j f; unfold adminNeed; omega))]
    · rfl
  have eq := sameAdmin d (Pure.input f) (context j f) (project j f.owner) hit (f.gas-115)
  rw [← installed] at eq
  suffices observed : observe j f.owner
      (EVM.Storage.run d.runtime (Pure.input f) (context j f) (f.gas-115) (project j f.owner)) =
      some (adminReceipt d j {f with gas := f.gas-115}) by
    refine (eval_storage_at (j := j) (f := f) eq ?_).trans observed
    intro missing
    unfold observe at observed
    rw [missing] at observed
    contradiction
  rw [upgradeRun d (Pure.input f) (context j f) (project j f.owner) hit]
  simp only [adminReceipt,adminNeed,adminFee,Pure.input,context]
  by_cases allowed : d.admin.val = f.sender.val ∧ f.value = 0
  · by_cases deny : f.readOnly = true ∨ f.gas - 115 < 68 +
        max 2301 (upgradeFee (project j f.owner) (context j f))
    all_goals
      simp only [context] at deny
      simp only [allowed,deny,true_and,↓reduceIte,observe,patch_project] <;> rfl
  · by_cases low : f.gas - 115 < 65 <;>
      simp only [allowed,low,↓reduceIte,observe,patch_project] <;> rfl

end FormalEVM.Proof.Account.Proxy
