import FormalEVM.Proof.LibraryHistory

namespace FormalEVM.Proof.LibraryClient
open World World.Execution
open EVM.Deployment (initial AccessList accessFee)
open Account (vacant publish launch pricedLaunch)
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

structure Budget where
  gas : Nat
  access : AccessList := []

def Budget.funds (b : Budget) (base total : Nat) :=
  max base total + accessFee b.access ≤ b.gas

def Created (s : Sites) (init localInit externalInit : Bytes) (sender : Address)
    (l : Calls.Ledger Accounts) (x y z : Budget) (j : State) :=
  ∃ a b, launch init l sender s.shared x.gas x.access = some a ∧
    launch localInit a.ledger sender s.direct y.gas y.access = some b ∧
    launch externalInit b.ledger sender s.linked z.gas z.access = some j

def AtRest (s : Sites) (l : Calls.Ledger Accounts) (j : State) :=
  ∀ a, if a = s.shared ∨ a = s.direct ∨ a = s.linked then
          j.ledger.nonce a = 1 ∧ ∀ k, j.ledger.state.current a k = 0
        else j.ledger.nonce a = l.nonce a ∧ j.ledger.code a = l.code a ∧
          j.ledger.state.current a = l.state.current a

variable {lib : DSL.Contract} {name : String} {init rt locInit loc extInit ext : Bytes}
  {base total lb lt eb et sig good bad sharedGood sharedBad : Nat}
  {early unknown : EVM.Input → Nat} {rs : List LibraryABI.Row}
  {s : Sites} {sender : Address} {nonce : Nat}

def Sites.derived (s : Sites) (sender : Address) (nonce : Nat) :=
  EVM.Create.Sequence sender nonce s.shared s.direct s.linked

/-- The three addresses are derived from the same EOA. As in Deployment.run
    the envelope validates the sender and handles fees and nonce settlement.
    For every admissible ledger and budget, establish the installation from
    initcode, then cover all finite histories of these three code addresses. -/
theorem Delivery.deploy
    (d : Delivery lib name s.shared rt sig good bad sharedGood sharedBad
      locInit loc extInit ext lb lt eb et)
    (cert : LibraryABI.Certified lib init rt base total early unknown rs)
    (sites : s.derived sender nonce)
    {l : Calls.Ledger Accounts} (free : vacant l s.shared)
    (freeL : vacant l s.direct) (freeE : vacant l s.linked)
    {x y z : Budget} (fund : x.funds base total)
    (fundL : y.funds lb lt) (fundE : z.funds eb et) :
    ∃ j, ∃ r : LibraryABI.Row, Created s init locInit extInit sender l x y z j ∧
      AtRest s l j ∧ Ready s rt loc ext j ∧
      r.id = sig ∧ r.success = sharedGood ∧ r.failure = sharedBad ∧ r.method ∈ lib.methods ∧
      Paired lib name s.shared r rt loc ext good bad ∧
      Lifetime s (LibraryABI.invoice rs early unknown) r good bad j := by
  obtain ⟨r,key,g,f,m,localPrice,remotePrice,pair⟩ := d.checked
  obtain ⟨_,_,_,_,ab,ac,bc,_,_,_,oa,ob,oc⟩ := sites
  let a := publish l s.shared rt (initial s.shared.val x.access)
  let b := publish a.ledger s.direct loc (initial s.direct.val y.access)
  let j := publish b.ledger s.linked ext (initial s.linked.val z.access)
  have second : vacant a.ledger s.direct := by
    simp [vacant,a,publish,Ne.symm ab,freeL.1,freeL.2]
  have third : vacant b.ledger s.linked := by
    simp [vacant,b,a,publish,Ne.symm ac,Ne.symm bc,freeE.1,freeE.2]
  have ready : Ready s rt loc ext j := by
    refine ⟨?_,?_,?_,?_⟩
    · intro frame allowed
      have bound : 10 < frame.codeAt.val := by
        rcases allowed with h|h|h <;> rw [h] <;> assumption
      simp [Calls.precompile,Nat.not_le.mpr bound]
    · simp [j,b,a,publish,ab,ac]
    · simp [j,b,publish,bc]
    · simp [j,publish]
  refine ⟨j,r,⟨a,b,pricedLaunch sender cert.creation free fund,
    pricedLaunch sender localPrice second fundL,pricedLaunch sender remotePrice third fundE⟩,
    ?_,ready,key,g,f,m,pair,ready.history cert pair⟩
  intro addr
  split
  · next inside =>
      rcases inside with h | h | h <;> subst addr <;>
        simp [j,b,a,publish,initial,ab,ac,bc]
  · next outside =>
      simp only [not_or] at outside
      simp [j,b,a,publish,outside.1,outside.2.1,outside.2.2]

/-- A closed target for a bundle. The same invoice explains all
    deployments and all calls. The CREATE sequence is checked even if no
    history is requested. -/
def Program (lib : DSL.Contract) (name : String) (s : Sites) (sender : Address) (nonce : Nat)
    (init rt locInit loc extInit ext : Bytes)
    (base total lb lt eb et sig good bad sharedGood sharedBad : Nat) :=
  s.derived sender nonce ∧
  ∃ early unknown rs, LibraryABI.Certified lib init rt base total early unknown rs ∧
  ∀ l, vacant l s.shared → vacant l s.direct → vacant l s.linked →
  ∀ x y z : Budget, x.funds base total → y.funds lb lt → z.funds eb et →
  ∃ j, ∃ r : LibraryABI.Row, Created s init locInit extInit sender l x y z j ∧
    AtRest s l j ∧ Ready s rt loc ext j ∧
    r.id = sig ∧ r.success = sharedGood ∧ r.failure = sharedBad ∧ r.method ∈ lib.methods ∧
    Paired lib name s.shared r rt loc ext good bad ∧
    Lifetime s (LibraryABI.invoice rs early unknown) r good bad j

theorem Delivery.program
    (d : Delivery lib name s.shared rt sig good bad sharedGood sharedBad
      locInit loc extInit ext lb lt eb et)
    (cert : LibraryABI.Certified lib init rt base total early unknown rs)
    (sites : s.derived sender nonce) :
    Program lib name s sender nonce init rt locInit loc extInit ext
      base total lb lt eb et sig good bad sharedGood sharedBad :=
  ⟨sites,early,unknown,rs,cert,fun _ a b c _ _ _ x y z => d.deploy cert sites a b c x y z⟩

end FormalEVM.Proof.LibraryClient
