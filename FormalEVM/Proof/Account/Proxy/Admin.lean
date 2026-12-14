import FormalEVM.Proof.Account.Proxy.Route
import FormalEVM.Proof.Blocks

namespace FormalEVM.Proof.Account.Proxy
open Steps
open EVM
set_option maxRecDepth 9000
set_option maxHeartbeats 1600000

private theorem authorize (d : Config) (i : Input) (e : Storage.Env) (s : Storage.State)
    (hit : read 4 i.data = Proxy.selector) :
    Storage.Plain d.runtime i e {} s 60
      ⟨if d.admin.val = e.caller ∧ i.value = 0 then 113 else 79,[],[]⟩ s := by
  refine Storage.join (Storage.Path.ofPure (routeAdmin d i hit)) (k := 30) ?_
  let ok := flag (d.admin.val = e.caller)
  let deny := flag (ok = 0)
  refine Storage.first (g := 1) (b := ⟨84,[],[]⟩) (t := s) (Storage.step_next (by simp only [EVM.step,show (d.runtime[83]?.getD 0).toNat = 91 from rfl] <;> rfl)) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨85,[e.caller],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨106,[d.admin.val,e.caller],[]⟩) (t := s) ?_ (by simp) ?_
  · exact Storage.step_next (push20 rfl d.readAdmin)
  refine Storage.first (g := 3) (b := ⟨107,[ok],[]⟩) (t := s) (Storage.step_next (by simp only [EVM.step,show (d.runtime[106]?.getD 0).toNat = 20 from rfl] <;> rfl)) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨108,[deny],[]⟩) (t := s) (Storage.step_next (by simp only [EVM.step,show (d.runtime[107]?.getD 0).toNat = 21 from rfl] <;> rfl)) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨109,[i.value,deny],[]⟩) (t := s) (Storage.step_next (by simp only [EVM.step,show (d.runtime[108]?.getD 0).toNat = 52 from rfl] <;> rfl)) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨110,[i.value ||| deny],[]⟩) (t := s) (Storage.step_next (by simp only [EVM.step,show (d.runtime[109]?.getD 0).toNat = 23 from rfl] <;> rfl)) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨112,[79,i.value ||| deny],[]⟩) (t := s) (Storage.step_next (push1 rfl rfl)) (by simp) ?_
  refine Storage.one ?_ (by simp)
  have zero : i.value ||| deny = 0 ↔ d.admin.val = e.caller ∧ i.value = 0 := by
    rw [Nat.or_eq_zero_iff]
    by_cases h : d.admin.val = e.caller <;> simp [deny,ok,flag,h]
  rw [Storage.branchWord rfl (by rw [d.jumps]; split <;> decide)]
  by_cases ok : d.admin.val = e.caller ∧ i.value = 0
  · rw [ite_eq_left (zero.mpr ok),ite_eq_left ok]
  · rw [ite_eq_right (mt zero.mp ok),ite_eq_right ok]

def upgradeFee (s : Storage.State) (e : Storage.Env) := Storage.writePrice s e tag 1

theorem upgradeRun (d : Config) (i : Input) (e : Storage.Env) (s : Storage.State)
    (hit : read 4 i.data = Proxy.selector) (gas : Nat) :
    Storage.run d.runtime i e gas s =
    if d.admin.val = e.caller ∧ i.value = 0 then
      if e.static = true ∨ gas < 68 + max 2301 (upgradeFee s e) then (.exception,s)
      else (.done false [] (gas-(68+upgradeFee s e)),s.store e tag 1)
    else if gas < 65 then (.exception,s) else (.done true [] (gas-65),s) := by
  have p := authorize d i e s hit
  by_cases h : d.admin.val = e.caller ∧ i.value = 0
  · rw [ite_eq_left h] at p ⊢
    have t : Storage.Plain d.runtime i e {} s 68 ⟨117,[tag,1],[]⟩ s := by
      refine Storage.join p (k := 8) ?_
      refine Storage.first (g := 3) (b := ⟨115,[1],[]⟩) (t := s) (Storage.step_next (push1 rfl rfl)) (by simp) ?_
      refine Storage.first (g := 2) (b := ⟨116,[0,1],[]⟩) (t := s) (Storage.step_next (by simp only [EVM.step,show (d.runtime[115]?.getD 0).toNat = 95 from rfl] <;> rfl)) (by simp) ?_
      exact Storage.one (Storage.step_next (by simp only [EVM.step,show (d.runtime[116]?.getD 0).toNat = 25 from rfl] <;> rfl)) (by simp)
    cases w : e.static
    · simp only [Bool.false_eq_true,false_or]
      have q := t.trans (Storage.writeStep rfl w (by simp))
      have stop : Storage.step d.runtime i e ⟨118,[],[]⟩ (s.store e tag 1) = .halt 0 false [] :=
        Storage.step_halt (by simp only [EVM.step,show (d.runtime[118]?.getD 0).toNat = 0 from rfl] <;> rfl)
      rw [Storage.finish q stop,Nat.add_zero,Nat.max_eq_left q.cost_le_need,
        Nat.max_eq_right (Nat.le_add_right _ _)]
      rfl
    · rw [ite_eq_left (.inl rfl)]
      exact Storage.fail t (Storage.staticWrite rfl w) gas
  · rw [ite_eq_right h] at p ⊢
    have q : Storage.Plain d.runtime i e {} s 65 ⟨82,[0,0],[]⟩ s := by
      refine Storage.join p (k := 5) ?_
      refine Storage.first (g := 1) (b := ⟨80,[],[]⟩) (t := s) (Storage.step_next (by simp only [EVM.step,show (d.runtime[79]?.getD 0).toNat = 91 from rfl] <;> rfl)) (by simp) ?_
      refine Storage.first (g := 2) (b := ⟨81,[0],[]⟩) (t := s) (Storage.step_next (by simp only [EVM.step,show (d.runtime[80]?.getD 0).toNat = 95 from rfl] <;> rfl)) (by simp) ?_
      exact Storage.one (Storage.step_next (by simp only [EVM.step,show (d.runtime[81]?.getD 0).toNat = 95 from rfl] <;> rfl)) (by simp)
    exact Storage.finish q (g := 0) (r := true) (data := [])
      (Storage.step_halt (by simp only [EVM.step,show (d.runtime[82]?.getD 0).toNat = 253 from rfl] <;> rfl)) gas

end FormalEVM.Proof.Account.Proxy
