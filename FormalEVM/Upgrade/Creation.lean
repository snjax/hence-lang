import FormalEVM.Upgrade.Receipt
import FormalEVM.EVM.Deployment

namespace FormalEVM.Upgrade.Creation
open EVM World.Examples.Quota
set_option maxRecDepth 5000

def env (sender addr : Nat) : Storage.Env := {caller := sender,self := addr}

private theorem guard (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain init i e {} s 15 ⟨if i.value = 0 then 4 else 21,[],[]⟩ s := by
  refine Storage.first (g := 2) (b := ⟨1,[i.value],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨3,[21,i.value],[]⟩) (t := s) rfl (by simp) ?_
  exact Storage.one (Storage.branchWord rfl (by decide +kernel)) (by simp)

private theorem attached (i : Input) (e : Storage.Env) (s : Storage.State)
    (payment : i.value ≠ 0) (gas : Nat) :
    Storage.run init i e gas s =
      if gas < 20 then (.exception,s) else (.done true [] (gas-20),s) := by
  have start := guard i e s
  rw [ite_eq_right payment] at start
  have tail : Storage.Plain init i e ⟨21,[],[]⟩ s 5 ⟨24,[0,0],[]⟩ s := by
    refine Storage.first (g := 1) (b := ⟨22,[],[]⟩) (t := s) rfl (by simp) ?_
    refine Storage.first (g := 2) (b := ⟨23,[0],[]⟩) (t := s) rfl (by simp) ?_
    exact Storage.one rfl (by simp)
  exact Storage.stop (r := true) (data := []) (Storage.join start tail) rfl gas

private theorem setup (i : Input) (e : Storage.Env) (s : Storage.State) (free : i.value = 0) :
    Storage.Plain init i e {} s 20 ⟨7,[1,e.caller],[]⟩ s := by
  have start := guard i e s
  rw [ite_eq_left free] at start
  refine Storage.join (k := 5) start ?_
  refine Storage.first (g := 2) (b := ⟨5,[e.caller],[]⟩) (t := s) rfl (by simp) ?_
  exact Storage.one rfl (by simp)

private theorem prepare (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain init i e ⟨8,[],[]⟩ s 5 ⟨11,[0,1],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨10,[1],[]⟩) (t := s) rfl (by simp) ?_
  exact Storage.one rfl (by simp)

private theorem runtime (i : Input) :
    Path init i ⟨12,[],[]⟩ 64 ⟨20,[0,226],code⟩ := by
  refine Path.first (g := 3) (b := ⟨14,[226],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨15,[226,226],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨17,[25,226,226],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨18,[0,25,226,226],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 51) (b := ⟨19,[226],code⟩) ?_ (by simp) ?_
  · change Action.next (3 + 3*words 226 + expand [] 0 226)
      ⟨19,[226],put [] 0 (slice init 25 226)⟩ = _
    rw [show put [] 0 (slice init 25 226) = code by decide +kernel]
    rfl
  exact Path.first (g := 2) (b := ⟨20,[0,226],code⟩) rfl (by simp) (.refl _)

private theorem deploy (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.step init i e ⟨20,[0,226],code⟩ s = .halt 0 false code := by
  apply Storage.step_halt
  change Action.halt (expand code 0 226) false (slice code 0 226) = _
  rw [show slice code 0 226 = code by decide +kernel]
  rfl

def owner (sender addr : Nat) (access : Deployment.AccessList) :=
  (Deployment.initial addr access).store (env sender addr) 1 sender

def installed (sender addr : Nat) (access : Deployment.AccessList) :=
  (owner sender addr access).store (env sender addr) 0 1

def cost (sender addr : Nat) (access : Deployment.AccessList) :=
  20 + Storage.writePrice (Deployment.initial addr access) (env sender addr) 1 sender +
    5 + Storage.writePrice (owner sender addr access) (env sender addr) 0 1 + 64

theorem constructorRun (sender addr : Nat) (access : Deployment.AccessList) (gas : Nat) :
    Storage.run init ⟨[],0⟩ (env sender addr) gas (Deployment.initial addr access) =
      if gas < cost sender addr access then (.exception,Deployment.initial addr access)
      else (.done false code (gas - cost sender addr access),installed sender addr access) := by
  let e := env sender addr
  let st := Deployment.initial addr access
  have p := setup ⟨[],0⟩ e st rfl
  have q := p.trans (Storage.writeStep rfl rfl (by simp))
  have r := q.trans (prepare _ _ _)
  have t := r.trans (Storage.writeStep rfl rfl (by simp))
  have u := t.trans (Storage.Path.ofPure (runtime _))
  have large : 20000 ≤ Storage.writePrice (st.store e 1 e.caller) e 0 1 := by
    change 20000 ≤ (if (st.store e 1 e.caller).warm 0 then 0 else 2100) + 20000
    exact Nat.le_add_left _ _
  have threshold : max
      (max (max (max 20 (20 + max 2301 (Storage.writePrice st e 1 e.caller)))
        (20 + Storage.writePrice st e 1 e.caller + 5))
        (20 + Storage.writePrice st e 1 e.caller + 5 +
         max 2301 (Storage.writePrice (st.store e 1 e.caller) e 0 1)))
      (20 + Storage.writePrice st e 1 e.caller + 5 +
        Storage.writePrice (st.store e 1 e.caller) e 0 1 + 64) =
      20 + Storage.writePrice st e 1 e.caller + 5 +
        Storage.writePrice (st.store e 1 e.caller) e 0 1 + 64 := by omega
  rw [threshold] at u
  exact Storage.stop u (deploy _ _ _) gas

theorem initialModel (creator : World.Address) (addr : Nat) (access : Deployment.AccessList) :
    Represents (installed creator.val addr access) (genesis creator) := by
  have who : creator.val < modulus := Nat.lt_trans creator.isLt (by decide)
  have empty : (Deployment.initial addr access).Valid := fun _ _ => (show 0 < modulus by decide)
  have valid : (installed creator.val addr access).Valid :=
    (empty.store (env creator.val addr) 1 who).store _ _ (by decide)
  refine ⟨valid,?_⟩
  intro k
  change (wordsOf (installed creator.val addr access) (slot k)).val = genesis creator k.key
  simp [wordsOf,Nat.mod_eq_of_lt (valid _ (slot k).isLt)]
  cases k <;> simp [installed,owner,Storage.State.store,Deployment.initial,slot,Cell.key,
    genesis,admin,version,used,limit] <;> omega

theorem deployment (creator : World.Address) (addr value gas : Nat)
    (access : Deployment.AccessList) :
    let intrinsic := Deployment.base init + Deployment.accessFee access
    Deployment.run init creator.val addr value gas access =
      if value = 0 then Deployment.install gas intrinsic
        (intrinsic + cost creator.val addr access + Deployment.deposit code)
        code (installed creator.val addr access)
      else Deployment.reject gas intrinsic (intrinsic+20) [] := by
  dsimp only
  split
  next free =>
    subst value
    apply Deployment.success (by decide +kernel) (by decide +kernel) ?_
      (constructorRun creator.val addr access)
    change 0 + Storage.refundDelta 0 0 creator.val + Storage.refundDelta 0 0 1 = 0
    simp [Storage.refundDelta]
  next payment =>
    exact Deployment.reversion (by decide +kernel) (attached _ _ _ payment) gas

theorem initializes (creator : World.Address) :
    protocol.initializes creator.val [] ⟨.success 0,[]⟩ (genesis creator) := by
  refine ⟨DSL.Examples.Quota.checked,by simp [DSL.Ty.fits,creator.isLt],
    {result := .success 0,updates := [.assign admin creator.val,.assign version 1]},
    rfl,rfl,?_,(history (created creator)).1⟩
  intro k
  by_cases tag : k = version
  · subst k; exact ⟨Nat.zero_le _,rfl⟩
  by_cases who : k = admin
  · subst k; exact ⟨Nat.zero_le _,rfl⟩
  simp [DSL.equation,DSL.Update.target,Ne.symm who,Ne.symm tag,DSL.Equation.holds,
    genesis,tag,who,DSL.empty]

/-- Ordinary transaction with a nonzero creator, no ETH and no access list.
    The gas total includes both transaction overhead and deployed bytes. -/
theorem standard (creator : World.Address) (sender : creator.val ≠ 0) (addr gas : Nat) :
    Deployment.run init creator.val addr 0 gas [] =
    Deployment.install gas 56960 146449 code (installed creator.val addr []) := by
  rw [deployment]
  have intrinsic : Deployment.base init = 56960 := by decide +kernel
  have first : Storage.writePrice (Deployment.initial addr []) (env creator.val addr)
      1 creator.val = 22100 := by
    simp [Storage.writePrice,Deployment.initial,env,Storage.sstoreCost,sender]
  have second : Storage.writePrice (owner creator.val addr []) (env creator.val addr)
      0 1 = 22100 := rfl
  rw [intrinsic,cost,first,second]
  rfl

end FormalEVM.Upgrade.Creation
