import FormalEVM.IR.Auto.Batch.PairHistory

/-! A transaction-boundary code change for a Fixed contract with one address
table and one pair table. The source migration preserves the whole pair
function. Physical agreement and separation use the same scope on both sides. -/
namespace FormalEVM.IR.Auto.Batch.PairHistory
open EVM World.Execution DSL.Fixed FrameProof Coverage

variable {α β : Type}

/-- Empty names are reserved zero slots. Only a suffix of such slots can
be claimed by later declarations. The physical width must remain unchanged. -/
def retains : List String → List String → Bool
  | [], [] => true
  | old :: os, new :: ns =>
    if old.isEmpty then (os.all String.isEmpty && os.length == ns.length)
    else old == new && retains os ns
  | _, _ => false

/-- The two table names count as fields. Only the address table occupies
consecutive slots. Pair keys lie above the end of this prefix. -/
structure Migration (previous current : List String) (left : α → List Nat) (right : β → List Nat)
    (leftPairs : α → Nat → Nat → Nat) (rightPairs : β → Nat → Nat → Nat)
    (P : α → Prop) (Q : β → Prop) (extend : α → β) : Prop where
  names : retains previous current = true
  width : ∀ a, (left a).length = previous.length + (2^160 - 2) ∧ (left a).length ≤ 2^161
  slots : ∀ a, right (extend a) = left a
  pairs : ∀ a, rightPairs (extend a) = leftPairs a
  preserves : ∀ a, Words left a → (∀ x y, leftPairs a x y < modulus) → P a → Q (extend a)

variable {previous current : List String} {left : α → List Nat} {right : β → List Nat}
  {leftPairs : α → Nat → Nat → Nat} {rightPairs : β → Nat → Nat → Nat}
  {P : α → Prop} {Q : β → Prop} {extend : α → β}

theorem Migration.switch (m : Migration previous current left right leftPairs rightPairs P Q extend)
    {live : LP.Scope} {a : α} {s : Storage.State} (old : Ready live left leftPairs P a s) :
    Ready live right rightPairs Q (extend a) s := by
  have words := old.1.1.words old.2.1 (Nat.le_trans (m.width a).2 (by decide))
  refine ⟨⟨?_,?_⟩,old.2.1,m.preserves a words old.2.2.2 old.2.2.1,?_⟩
  · unfold Fits
    rw [m.slots]
    exact old.1.1
  · rw [m.pairs]
    exact old.1.2
  · rw [m.pairs]
    exact old.2.2.2

/-- Replace one image and open a fresh transaction over the previous world.
No constructor runs. Storage and nonces, including those of peers, survive. -/
def replaceImage (addr : World.Address) (code : Bytes) (prior : State) (op : Opening) : State :=
  op.enter {prior with ledger := {prior.ledger with
    code := fun x => if x = addr then code else prior.ledger.code x}}

/-- External requests are checked against the post-switch code map. Linked
includes the installed image, storage agreement and a clear transient guard
at every boundary, including the final state of an empty continuation. -/
def Continue (left : α → List Nat) (right : β → List Nat)
    (leftPairs : α → Nat → Nat → Nat) (rightPairs : β → Nat → Nat → Nat)
    (P : α → Prop) (Q : β → Prop) (extend : α → β)
    (code : Bytes) (router : Bucket.Plan) (events : List Event) (ds : List (Endpoint β))
    (gs : List (Group β)) (r w : List Nat) :=
  ∀ {a} (addr : World.Address) (prior : State) (op : Opening) (calls : List Invocation)
      (live : LP.Scope),
    Ready live left leftPairs P a (project prior addr) →
    World.Calls.precompile addr = false → (∀ i ∈ calls, Direct addr i.frame) →
    LP.Separate live → (∀ i ∈ calls, Covers ds r w live i.frame) →
    let images := fun x => if x = addr then code else prior.ledger.code x
    let start := replaceImage addr code prior op
    let ready := Ready live right rightPairs Q
    SupportedSeries addr code ready ds gs images calls →
    ready (extend a) (project prior addr) ∧
    start.ledger.state.current = prior.ledger.state.current ∧ start.ledger.nonce = prior.ledger.nonce ∧
    Linked addr images code ready start (extend a) ∧
    ∃ receipts final b, series calls start = some (receipts,final) ∧
      Explains (Linked addr images code ready) (Receipt router events right rightPairs ds (groups gs r w))
        calls start (extend a) receipts final b ∧
      Linked addr images code ready final b ∧ DSL.Fixed.History ds (extend a) b

theorem Migration.resume {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor β}
    {router : Bucket.Plan} {events : List Event} {ds : List (Endpoint β)}
    {gs : List (Group β)} {r w : List Nat}
    (m : Migration previous current left right leftPairs rightPairs P Q extend)
    (next : PairCertificate boot code plan ctor right rightPairs Q router events ds gs r w) :
    Continue left right leftPairs rightPairs P Q extend code router events ds gs r w := by
  intro a addr prior op calls live old native direct sep scope images start ready world
  have migrated := m.switch old
  have initial : Linked addr images code ready start (extend a) :=
    ⟨⟨by simp [start,replaceImage,Opening.enter],migrated.same rfl⟩,rfl,rfl⟩
  obtain ⟨receipts,final,b,ran,path,last,_⟩ :=
    historyUnder (P := fun _ => True) trivial (fun _ _ => trivial) next initial native direct sep scope
      (fun i mem _ _ online => world i mem ⟨online.1,online.2.1⟩)
  refine ⟨migrated,rfl,rfl,initial,receipts,final,b,ran,?_,last,source path⟩
  simp only [and_true] at path
  exact path

end FormalEVM.IR.Auto.Batch.PairHistory
