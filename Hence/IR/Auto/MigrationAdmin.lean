import Hence.IR.Auto.MigrationProxy
import Hence.IR.Auto.ProxyPrepare

/-! Certify the upgrade arm of a plain migration proxy at its actual
    destinations. A separate certificate checks the delegated calls.
    The authorization step precedes any use of the width table. -/
namespace Hence.IR.Auto.Migration.Admin
open EVM Proof.Account.Proxy Region

def entry (mode : Prepare.Mode) := Prepare.adminPC 0 mode + 44

def authorize (d : Config) (c : Bytes) (pc fail : Nat) :=
  sees c pc [.op 0x5b,.op 0x33,.lit 20 d.admin.val,.op 0x14,.op 0x15,
    .op 0x34,.op 0x17,.lit 1 fail,.op 0x57]

def check (d : Config) (mode : Prepare.Mode) (c : Bytes) :=
  let pc := Prepare.adminPC 0 mode
  let fail := pc - 4
  Prepare.header c 0 pc && reject c fail && authorize d c pc fail &&
    Recode.loadVersion c (pc+30) && decide (pc+40 ∈ jumpdests c) &&
    Recode.testVersion c (pc+30) fail

variable {d : Config} {c : Bytes} {mode : Prepare.Mode} {pc fail : Nat} {i : Input}

private theorem request (header : Prepare.header c 0 pc = true)
    (deny : reject c fail = true) (ok : authorize d c pc fail = true)
    (e : Storage.Env) (s : Storage.State) (hit : read 4 i.data = Proof.Account.Proxy.selector) :
    Storage.Plain c i e {} s 60
      ⟨if d.admin.val = e.caller ∧ i.value = 0 then pc+30 else fail,[],[]⟩ s := by
  have route := Prepare.route header i
  rw [ite_eq_left hit] at route
  simp only [authorize,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨label,caller,⟨push,admin⟩,eq,zero,value,or,⟨addr,failPC⟩,jump,_⟩ := ok
  refine Storage.join (Storage.Path.ofPure route) (k := 30) ?_
  refine Storage.first (op5b label) (by simp) ?_
  refine Storage.first (op33 caller) (by simp) ?_
  refine Storage.first (Storage.step_next (Proof.Steps.push20 push admin)) (by simp) ?_
  refine Storage.first (op14 eq) (by simp) ?_
  refine Storage.first (op15 zero) (by simp) ?_
  refine Storage.first (op34 value) (by simp) ?_
  refine Storage.first (op17 or) (by simp) ?_
  refine Storage.first (Storage.step_next (Proof.Steps.push1 addr failPC)) (by simp) ?_
  refine Storage.one ?_ (by simp)
  rw [Storage.branchWord jump (rejectDestination deny)]
  have valid : i.value ||| flag (flag (d.admin.val = e.caller) = 0) = 0 ↔
      d.admin.val = e.caller ∧ i.value = 0 := by
    rw [Nat.or_eq_zero_iff]
    by_cases h : d.admin.val = e.caller <;> simp [flag,h]
  by_cases auth : d.admin.val = e.caller ∧ i.value = 0
  · rw [ite_eq_left (valid.mpr auth),ite_eq_left auth]
  · rw [ite_eq_right (mt valid.mp auth),ite_eq_right auth]

theorem allowed (ok : check d mode c = true) (e : Storage.Env) (s : Storage.State)
    (hit : read 4 i.data = Proof.Account.Proxy.selector) :
    if d.admin.val = e.caller ∧ i.value = 0 ∧ s.current tag = 0 then
      Reached c i e s 2190 ⟨entry mode,[],[]⟩ (s.touch tag)
    else Finished c i e s 2195 true [] s := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨header,deny⟩,auth⟩,load⟩,dest⟩,test⟩ := ok
  exact Recode.version deny load dest test (request header deny auth e s hit)

open World.Execution

theorem denied {a : DSL.Contract} {l : Layout} {j : State} {f : World.Frame}
    (ok : check d mode c = true) (h : WorldReady a l c j f)
    (hit : read 4 f.data = Proof.Account.Proxy.selector)
    (refuse : ¬ (d.admin = f.sender ∧ f.value = 0 ∧ j.ledger.state.current f.owner tag = 0)) :
    Gate.Tariff j f 2195 true [] (project j f.owner) := by
  have step := allowed (i := World.Pure.input f) ok (World.Execution.context j f) (project j f.owner) hit
  rw [ite_eq_right (fun x => refuse ⟨Fin.ext x.1,x.2⟩)] at step
  exact h.tariff step

end Hence.IR.Auto.Migration.Admin
