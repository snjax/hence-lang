import FormalEVM.Proof.ViewRouter.Linked
import FormalEVM.IR.Auto.Version

/-! Link certified scalar views independently of the constructor's shape.
The Version evidence binds both programs to their source and actual bytes.
For a parameterized peer, the argument bytes are universally quantified. -/
namespace FormalEVM.Proof.ViewRouter
open World World.Execution DSL.ViewRouter
open IR.Auto (Version Layout Durable Transactions)

structure Versioned (raw : List Nat) (a : Address) (init rt : Bytes) (base total : Nat)
    (src : List Nat) (boot server : Bytes) (d : DSL.Contract) (l : Layout) (param : Bool) : Prop where
  client : Delivery raw a init rt base total true
  peer : Version src d l boot server param
  ordinary : Calls.precompile a = false
  subset : (description raw).rows.all (matchesPeer d) = true
  durable : Durable l

variable {raw src : List Nat} {a : Address} {init rt boot server : Bytes}
  {base total : Nat} {d : DSL.Contract} {l : Layout} {param : Bool}

theorem Versioned.link (cert : Versioned raw a init rt base total src boot server d l param) :
    Link raw a init rt base total d l server :=
  ⟨cert.client,cert.peer.runtime,cert.ordinary,cert.subset⟩

/-- Recover the storage premise of a linked view from a successful CREATE
and any modeled history of peer calls. Matching the world snapshot to the
last persistent state and bounding transaction-original words stay explicit. -/
def AfterCreate (a : Address) (boot server : Bytes) (d : DSL.Contract) (l : Layout)
    (param : Bool) : Prop :=
  ∀ {sender value gas access c paid data s t} {j : State},
    sender < 2^160 → (param = false → data = []) →
    EVM.Deployment.run (boot ++ data) sender a.val value gas access = .created c s paid →
    Transactions c s t → t.current = (project j a).current →
    j.ledger.code a = c →
    (∀ k, k < EVM.modulus → j.ledger.state.original a k < EVM.modulus) →
    Ready d l server j a

theorem Versioned.history (cert : Versioned raw a init rt base total src boot server d l param) :
    AfterCreate a boot server d l param := by
  intro sender value gas access c paid data s t j caller suffix created calls current installed original
  obtain ⟨rfl,start⟩ := cert.peer.fresh caller suffix created
  have final := cert.peer.runtime.transactions cert.durable start
    (calls.boundary (next := project j a) current)
  exact ⟨installed,final.1,original⟩

def PairedVersion (raw : List Nat) (a : Address) (init rt : Bytes) (base total : Nat)
    (src : List Nat) (boot server : Bytes) (param : Bool) : Prop :=
  ∃ d l, Versioned raw a init rt base total src boot server d l param ∧
    Resolves raw a rt d l server ∧ AfterCreate a boot server d l param

theorem Versioned.paired (cert : Versioned raw a init rt base total src boot server d l param) :
    PairedVersion raw a init rt base total src boot server param :=
  ⟨d,l,cert,cert.link.execute,cert.history⟩

end FormalEVM.Proof.ViewRouter
