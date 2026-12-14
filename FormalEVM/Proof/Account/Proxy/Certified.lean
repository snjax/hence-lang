import FormalEVM.Proof.Account.Proxy.History
import FormalEVM.Proof.Account.Proxy.Creation

namespace FormalEVM.Proof.Account.Proxy
open World World.Execution EVM.Deployment
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

def proxyCost (d : Config) := base d.creation + 55 + deposit d.runtime

variable {d : Config} {c c' : DSL.Contract} {init init' rt rt' : Bytes} {prices prices' : Prices}
    {intrinsic paid cost intrinsic' paid' cost' : Nat} {slot v u : String}
    {e : DSL.Expr} {g h : Bool} {target : Address} {j : State} {z : Snapshot}
    {l : Calls.Ledger Accounts}

theorem proxyPrice (d : Config) (p : Proof.Deployment.Price c init rt intrinsic paid) :
    Proof.Deployment.Price c d.creation d.runtime (base d.creation) (proxyCost d) :=
  Proof.Deployment.ofBoot p.initSpec (creation d)
    ⟨by
       rcases d with ⟨_,_,_,w⟩
       cases w
       · change 136 ≤ 49152; decide
       · change 140 ≤ 49152; decide,
     by rcases d with ⟨_,_,_,w⟩; cases w <;> rfl, rfl, rfl⟩

/-- The placement assumption concerns the CREATE envelope. No assumptions
    about the contents of a vacant address's storage are required. -/
structure Placement (d : Config) (target : Address) (l : Calls.Ledger Accounts) : Prop where
  distinct : d.first ≠ d.second
  first : d.first ≠ target
  second : d.second ≠ target
  free : vacant l target
  free1 : vacant l d.first
  free2 : vacant l d.second
  native : Calls.precompile target = false
  native1 : Calls.precompile d.first = false
  native2 : Calls.precompile d.second = false

/-- The three creations may have independent senders, access lists and budgets. -/
structure Setup where
  sender : Address
  gas : Nat
  access : AccessList

def Setup.enough (x : Setup) (intrinsic paid : Nat) :=
  max intrinsic paid + accessFee x.access ≤ x.gas

def Flights (d : Config) (target : Address) (init init' : Bytes) (l : Calls.Ledger Accounts)
    (x y p : Setup) (j : State) : Prop :=
  ∃ first second,
    launch init l x.sender d.first x.gas x.access = some first ∧
    launch init' first.ledger y.sender d.second y.gas y.access = some second ∧
    launch d.creation second.ledger p.sender target p.gas p.access = some j

private theorem pricedLaunch (price : Proof.Deployment.Price c init rt intrinsic paid)
    {x : Setup} (free : vacant l target) (budget : x.enough intrinsic paid) :
    launch init l x.sender target x.gas x.access =
      some (publish l target rt (initial target.val x.access)) := by
  exact Account.pricedLaunch x.sender price free budget

theorem launchAll (old : Proof.Deployment.Price c init rt intrinsic paid)
    (fresh : Proof.Deployment.Price c' init' rt' intrinsic' paid')
    (whereAt : Placement d target l) {x y p : Setup}
    (budget1 : x.enough intrinsic paid) (budget2 : y.enough intrinsic' paid')
    (budget : proxyCost d + accessFee p.access ≤ p.gas) :
    ∃ j, Flights d target init init' l x y p j ∧ Ready d target rt rt' slot j origin ∧
      ∀ k, j.ledger.state.current target k = 0 := by
  let a := publish l d.first rt (initial d.first.val x.access)
  let b := publish a.ledger d.second rt' (initial d.second.val y.access)
  let j := publish b.ledger target d.runtime (initial target.val p.access)
  have vacant2 : vacant a.ledger d.second := by
    simp [vacant,a,publish,Ne.symm whereAt.distinct,whereAt.free2.1,whereAt.free2.2]
  have vacant3 : vacant b.ledger target := by
    simp [vacant,b,a,publish,Ne.symm whereAt.first,Ne.symm whereAt.second,
      whereAt.free.1,whereAt.free.2]
  have budget3 : p.enough (base d.creation) (proxyCost d) := by
    unfold Setup.enough proxyCost
    unfold proxyCost at budget
    omega
  have zero (k : Nat) : j.ledger.state.current target k = 0 := by simp [j,publish,initial]
  refine ⟨j,⟨a,b,pricedLaunch old whereAt.free1 budget1,pricedLaunch fresh vacant2 budget2,
    pricedLaunch (proxyPrice d old) vacant3 budget3⟩,
    ⟨?_,?_,?_,whereAt.native,whereAt.native1,whereAt.native2,zero tag,?_⟩,zero⟩
  · simp [j,publish]
  · simp [j,b,a,publish,whereAt.first,whereAt.distinct]
  · simp [j,b,publish,whereAt.second]
  · intro k _
    exact ⟨zero k,Nat.lt_of_le_of_lt (Nat.le_of_eq (zero k)) (show 0 < EVM.modulus by decide)⟩

def Lifetime (d : Config) (target : Address) (rt rt' : Bytes) (slot u : String)
    (e : DSL.Expr) (c c' : DSL.Contract) (j : State) (z : Snapshot) : Prop :=
  ∀ calls, (∀ i ∈ calls, Direct target i.frame) →
    ∃ receipts final last, Audit d target rt rt' slot u e c c' calls j z receipts final last

/-- A parameterized, two-version proxy certificate. Both underlying programs
    retain their own raw failure and gas semantics. Only successful writes
    are replayed in the common mathematical state. -/
structure Certified (d : Config) (c c' : DSL.Contract) (init rt init' rt' : Bytes)
    (slot u : String) (e : DSL.Expr) : Prop where
  methods : ∃ v g h, DSL.Account.Shape c slot v u e g ∧ DSL.Account.Shape c' slot v u e h ∧
    EVM.methodID (v ++ "(address)") ≠ EVM.methodID (u ++ "(uint256)") ∧
    EVM.methodID (v ++ "(address)") ≠ selector ∧ EVM.methodID (u ++ "(uint256)") ≠ selector
  price : Proof.Deployment.Price c d.creation d.runtime (base d.creation) (proxyCost d)
  sound : ∀ {target j z}, Ready d target rt rt' slot j z →
    Lifetime d target rt rt' slot u e c c' j z
  deploy : ∃ b p b' p', Proof.Deployment.Price c init rt b p ∧
    Proof.Deployment.Price c' init' rt' b' p' ∧
    ∀ {target l}, Placement d target l → ∀ x y proxy : Setup,
      x.enough b p → y.enough b' p' → proxyCost d + accessFee proxy.access ≤ proxy.gas →
      ∃ j, Flights d target init init' l x y proxy j ∧ Ready d target rt rt' slot j origin ∧
        (∀ k, j.ledger.state.current target k = 0) ∧ Lifetime d target rt rt' slot u e c c' j origin

theorem certify (d : Config)
    (old : Package prices c init rt intrinsic paid cost)
    (fresh : Package prices' c' init' rt' intrinsic' paid' cost')
    (source : DSL.Account.Shape c slot v u e g) (dest : DSL.Account.Shape c' slot v u e h)
    (clean : EVM.methodID (v ++ "(address)") ≠ selector ∧
      EVM.methodID (u ++ "(uint256)") ≠ selector) :
    Certified d c c' init rt init' rt' slot u e := by
  have sound {target j z} (r : Ready d target rt rt' slot j z) :
      Lifetime d target rt rt' slot u e c c' j z :=
    fun _ ok => r.audit old fresh source dest clean.2 ok
  refine ⟨⟨v,g,h,source,dest,(old.proofs source).1,clean⟩,proxyPrice d old.deployment,sound,
    _,_,_,_,old.deployment,fresh.deployment,?_⟩
  intro target l placement x y proxy a b p
  obtain ⟨j,flights,ready,zero⟩ := launchAll (slot := slot) old.deployment fresh.deployment
    placement a b p
  exact ⟨j,flights,ready,zero,sound ready⟩

end FormalEVM.Proof.Account.Proxy
