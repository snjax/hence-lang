import FormalEVM.Upgrade.Proxy.Execute

/-! Deployment linkage for the proxy. As in EVM.Deployment, creation
    transactions supply their validated fresh destinations. Only the new
    account projection is carried between creation transactions. -/
namespace FormalEVM.Upgrade.Proxy
open World World.Calls World.Execution World.Examples.Quota EVM.Deployment
open Creation
set_option maxRecDepth 5000

theorem secondSmall : Small Second.code :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem proxySmall (d : Addresses) : Small d.runtime := by
  refine ⟨show 68 < 256 by decide, rfl, ?_⟩
  change 21 ∈ [89,21]
  simp

theorem secondDeployment (creator : Address) (addr value gas : Nat) (access : AccessList) :
    let intrinsic := base Second.init + accessFee access
    EVM.Deployment.run Second.init creator.val addr value gas access =
      if value = 0 then install gas intrinsic
        (intrinsic + Small.cost Second.code creator.val addr access + deposit Second.code)
        Second.code (installed creator.val addr access)
      else EVM.Deployment.reject gas intrinsic (intrinsic+20) [] :=
  secondSmall.deployment creator addr value gas access

theorem proxyDeployment (d : Addresses) (creator : Address) (addr value gas : Nat)
    (access : AccessList) :
    let intrinsic := base d.creation + accessFee access
    EVM.Deployment.run d.creation creator.val addr value gas access =
      if value = 0 then install gas intrinsic
        (intrinsic + Small.cost d.runtime creator.val addr access + deposit d.runtime)
        d.runtime (installed creator.val addr access)
      else EVM.Deployment.reject gas intrinsic (intrinsic+20) [] :=
  (proxySmall d).deployment creator addr value gas access

/-- A sufficient budget derived from initcode and the actual runtime bytes,
    including zero bytes in either PUSH20 immediate. -/
def required (image : Bytes) (creator addr : Address) :=
  base (envelope image) + Small.cost image creator.val addr.val [] + deposit image

def place (l : Ledger Accounts) (addr : Address) (image : Bytes)
    (st : EVM.Storage.State) : Ledger Accounts :=
  {l with
    code := fun a => if a = addr then image else l.code a
    nonce := fun a => if a = addr then 1 else l.nonce a
    state := {l.state with current := fun a => if a = addr then st.current else l.state.current a}}

def create (initcode : Bytes) (creator addr : Address) (gas : Nat)
    (l : Ledger Accounts) : Option (Ledger Accounts) :=
  match EVM.Deployment.run initcode creator.val addr.val 0 gas [] with
  | .created image st _ => some (place l addr image st)
  | _ => none

private theorem createImage {image : Bytes} (small : Small image) (creator addr : Address)
    (l : Ledger Accounts) :
    create (envelope image) creator addr (required image creator addr) l =
      some (place l addr image (installed creator.val addr.val [])) := by
  rw [create,small.deployment]
  simp only [↓reduceIte,install,required,show accessFee [] = 0 from rfl,Nat.add_zero]
  rw [ite_eq_right (by omega),ite_eq_right (Nat.lt_irrefl _)]

def start (l : Ledger Accounts) : State :=
  {ledger := {l with state := {original := l.state.current,current := l.state.current}}}

def vacant (l : Ledger Accounts) (addr : Address) :=
  l.nonce addr == 0 && (l.code addr).isEmpty

/-- All three creations must have succeeded before any call is admitted. -/
def launchCode (initcode image : Bytes) (d : Addresses) (creator addr : Address) (l : Ledger Accounts) :
    Option State := do
  if !(vacant l d.first && vacant l d.second && vacant l addr) then return ← none
  let l ← create Upgrade.init creator d.first (required Upgrade.code creator d.first) l
  let l ← create initcode creator d.second (required image creator d.second) l
  let l ← create d.creation creator addr (required d.runtime creator addr) l
  return start l

def launch := launchCode Second.init Second.code

structure Destinations (d : Addresses) (addr : Address) : Prop where
  first : d.first ≠ addr
  second : d.second ≠ addr
  distinct : d.first ≠ d.second
  proxy : precompile addr = false
  impl1 : precompile d.first = false
  impl2 : precompile d.second = false

structure Live (d : Addresses) (j : State) (addr creator : Address)
    (image : Bytes := Second.code) : Prop extends Linked d j addr image where
  installed : Installed creator (project j addr)
  originals : ∀ k, k < EVM.modulus → j.ledger.state.original addr k < EVM.modulus

theorem launchedCode {initcode image : Bytes} (short : Small image)
    (two : initcode = envelope image) (d : Addresses) (creator addr : Address) (l : Ledger Accounts)
    (h : Destinations d addr)
    (vacant1 : vacant l d.first) (vacant2 : vacant l d.second) (vacantProxy : vacant l addr) :
    ∃ j, launchCode initcode image d creator addr l = some j ∧ Live d j addr creator image ∧
      Represents (project j addr) (genesis creator) ∧
      (∀ a, a ≠ addr → a ≠ d.first → a ≠ d.second →
        j.ledger.code a = l.code a ∧ j.ledger.state.current a = l.state.current a) := by
  have one : Upgrade.init = envelope Upgrade.code := rfl
  have three : d.creation = envelope d.runtime := rfl
  rw [launchCode,one,two,three,vacant1,vacant2,vacantProxy]
  simp only [Bool.and_self,Bool.not_true, Bool.false_eq_true, ↓reduceIte,Option.bind_eq_bind,
    Option.bind_some,createImage small,createImage short,createImage (proxySmall d)]
  refine ⟨_,rfl,?_⟩
  let st := installed creator.val addr.val []
  have same (l : Ledger Accounts) :
      (project (start (place l addr d.runtime st)) addr).current = st.current := by
    simp [project,start,place]
  have rep (l : Ledger Accounts) :
      Represents (project (start (place l addr d.runtime st)) addr) (genesis creator) := by
    have model := initialModel creator addr.val []
    refine ⟨?_,?_⟩
    · intro k hk; rw [same]; exact model.valid _ hk
    · unfold wordsOf; rw [same]; exact model.model
  refine ⟨⟨?_,⟨_,created creator,rep _⟩,?_⟩,rep _,?_⟩
  · exact ⟨by simp [start,place],by simp [start,place,h.first,h.distinct],
      by simp [start,place,h.second],h.proxy,h.impl1,h.impl2⟩
  · exact (rep _).valid
  · intro a a0 a1 a2
    simp [start,place,a0,a1,a2]

theorem launched (d : Addresses) (creator addr : Address) (l : Ledger Accounts)
    (h : Destinations d addr)
    (vacant1 : vacant l d.first) (vacant2 : vacant l d.second) (vacantProxy : vacant l addr) :
    ∃ j, launch d creator addr l = some j ∧ Live d j addr creator ∧
      Represents (project j addr) (genesis creator) ∧
      (∀ a, a ≠ addr → a ≠ d.first → a ≠ d.second →
        j.ledger.code a = l.code a ∧ j.ledger.state.current a = l.state.current a) :=
  launchedCode (initcode := Second.init) secondSmall rfl d creator addr l h vacant1 vacant2 vacantProxy

end FormalEVM.Upgrade.Proxy
