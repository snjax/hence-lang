import FormalEVM.Token.Migration
import FormalEVM.Proof.Activate
import FormalEVM.Proof.Constant

namespace FormalEVM.Token.Fixed
open EVM EVM.Deployment

/-- Implementation accounts receive the verified runtime without minting
    any supply. Only the proxy constructor performs issuance. -/
def shell : DSL.Contract := {name := "Implementation", methods := []}

def Bare (v : Version) (init : Bytes) (paid : Nat) : Prop :=
  Proof.Deployment.Price shell init v.runtime (base init) paid ∧ base init ≤ paid

theorem bare {v : Version} {init : Bytes} {paid cost : Nat}
    (body : ∀ i gas, EVM.run init i gas = (Proof.boot v.runtime cost i).settle gas)
    (fee : init.length ≤ 49152 ∧ validCode v.runtime = true ∧
      base init + cost + deposit v.runtime = paid) : Bare v init paid := by
  exact ⟨Proof.Deployment.ofBoot (Proof.initSpec (by decide +kernel) rfl rfl rfl)
    body ⟨fee.1,fee.2.1,rfl,fee.2.2⟩,by rw [←fee.2.2]; omega⟩

def genesis (v : Version) (sender : Nat) : DSL.State :=
  DSL.replace DSL.empty (.field "balance" sender) v.params.supply

def minted (v : Version) (sender addr : Nat) (access : AccessList) : Storage.State :=
  let entry := initial addr access
  let env := Creation.env sender addr
  let issued := entry.store env (balanceSlot sender) v.params.supply
  {issued with logs := entry.logs ++
    [⟨addr,[Creation.transferID,0,sender],write 32 v.params.supply⟩]}

def proxyFee (sender addr : Nat) (access : AccessList) :=
  if (initial addr access).warm (balanceSlot sender) then 21906 else 24006

def price (init rt : Bytes) (sender addr : Nat) (access : AccessList) :=
  base init + accessFee access + proxyFee sender addr access + deposit rt

def issuance (v : Version) (sender : Nat) :=
  [DSL.Effect.log "Transfer" [0,sender,v.params.supply]]

structure Boot (v : Version) (init rt : Bytes) : Prop where
  model : ∀ sender, sender ≠ 0 → sender < 2^160 →
    v.spec.initializes sender [] ⟨.success 0,issuance v sender⟩ (genesis v sender)
  execution : ∀ sender addr value gas access,
    let intrinsic := base init + accessFee access
    EVM.Deployment.run init sender addr value gas access =
    if value ≠ 0 then reject gas intrinsic (intrinsic + 20) []
    else if sender = 0 then reject gas intrinsic (intrinsic + 54) Creation.invalidReceiver
    else install gas intrinsic (price init rt sender addr access) rt (minted v sender addr access)

variable {v : Version} {init rt : Bytes} {sender addr gas : Nat} {access : AccessList}
  {tag : Nat} {keys : Scope}

theorem Boot.ready (h : Boot v init rt) (good : sender ≠ 0) (bound : sender < 2^160)
    (funded : price init rt sender addr access ≤ gas)
    (apart : Apart keys (.balance sender)) (reserved : ∀ c, keys c → tag ≠ c.slot)
    (safe : tag ≠ balanceSlot sender) :
    let st := minted v sender addr access
    EVM.Deployment.run init sender addr 0 gas access =
        .created rt st (price init rt sender addr access) ∧
      Stored v keys tag 0 st (genesis v sender) ∧
      Trace (Creation.env sender addr) (initial addr access) (issuance v sender) st.logs := by
  have ok := h.model sender good bound
  refine ⟨?_,⟨.deploy ok,?_,?_,reserved⟩,?_⟩
  · have enough : base init + accessFee access ≤ gas := by unfold price at funded; omega
    rw [h.execution]
    simp only [ne_eq,not_true_eq_false,ite_false,ite_eq_right good,install,
      ite_eq_right (Nat.not_lt_of_ge enough),ite_eq_right (Nat.not_lt_of_ge funded)]
  · intro c hc
    have empty : c.Matches (initial addr access) DSL.empty := rfl
    exact empty.store (b := .balance sender) (Creation.env sender addr) v.params.supply (apart c hc)
  · exact Storage.State.store_other (initial addr access) (Creation.env sender addr)
      (k := balanceSlot sender) (x := tag) (v := v.params.supply) safe
  · change Trace _ _ _ ((initial addr access).logs ++
      [⟨addr,[Creation.transferID,0,sender],write 32 v.params.supply⟩])
    have id : Creation.transferID = eventTopic "Transfer" := Creation.signatures.1
    rw [id]
    exact .event (by decide +kernel)

end FormalEVM.Token.Fixed
