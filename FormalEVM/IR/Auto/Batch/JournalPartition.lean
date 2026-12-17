import FormalEVM.IR.Auto.Batch.JournalWriter

/-! Classify the local part of a journal against the complete source ABI.
    A static ABI miss needs an empty revert or certified local exhaustion. The catalog
    must still cover all other local inputs, including nested visits. The
    writer has its own decoder and is checked by SelectedWriter and Dialogues.
    No history with missing calls is passed to the local Linked theorem. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay

/-- A catalog restriction (for instance a missing pair) cannot turn an
    otherwise valid input into a wire error merely because it reverted. -/
def staticRejection (source : LeafReplay.Source) (q : RecordedCall) : Bool :=
  source.staticMiss q.frame && dispatchMiss q

/-- The counts distinguish the declared writer selector (including short
    heads) from malformed static calls. The latter must fail before a child.
    The legacy catalog accounts for the entire journal iff both counts are 0. -/
private def counts (c : Leaf.Catalog Unit) (token : Address) (p : DSL.Bounded.Program)
    (writer : Nat) (qs : List RecordedCall) : Option (Nat × Nat) := do
  guard (p.runtime.valid && c.profile.spec == p.runtime)
  guard (p.abi.functions.map (fun h => EVM.methodID h.canonical)).Nodup
  guard (p.writers.map (fun a => EVM.methodID a.abi.canonical) == [writer])
  guard (!c.entries.any fun h => EVM.methodID h.canonical == writer)
  let mut special := 0
  let mut malformed := 0
  for q in qs do
    if !c.covers token (q.receipt.observed.map (·.frame)) then
      guard (q.frame.owner == token && q.frame.data.length ≥ 4 &&
        EVM.read 4 q.frame.data == writer && isolatedWriter token q)
      let [b] := q.receipt.observed | none
      guard (b.frame.owner == token && LeafReplay.Source.staticMiss (.bounded p) b.frame)
    if q.frame.owner != token then continue
    guard (q.frame.codeAt == token)
    if q.frame.value != 0 then
      guard (dispatchMiss q)
      malformed := malformed + 1
    else if q.frame.data.length ≥ 4 && EVM.read 4 q.frame.data == writer then
      special := special + 1
    else if !c.admits q.frame then
      guard (staticRejection (.bounded p) q)
      malformed := malformed + 1
  return (special,malformed)

def partitionOf (c : Leaf.Catalog Unit) (token : Address) (p : DSL.Bounded.Program)
    (writer : Nat) (qs : List RecordedCall) : Option (Nat × Nat) :=
  (counts c token p writer qs).filter fun pair =>
    c.covers token (visits qs) == (pair.1 == 0 && pair.2 == 0)

def partition (d : Option Deployment) (xs : List Request) (token : Address)
    (catalog : Catalogs) (p : DSL.Bounded.Program) (writer : Nat) : Option (Nat × Nat) := do
  let a ← d
  let (qs,_) ← driveJournal a.entry xs
  let keys := Leaf.Ledger.collect token (visits qs)
  if h : Leaf.Ledger.separated keys = true then
    partitionOf (catalog ⟨keys,h⟩) token p writer qs
  else none

def Partitioned (d : Option Deployment) (xs : List Request) (token : Address)
    (catalog : Catalogs) (initial : DSL.State) (p : DSL.Bounded.Program) (writer count : Nat) : Prop :=
  ∃ a qs k, ∃ dom : Leaf.Ledger.Domain, ∃ malformed : Nat,
    d = some a ∧ driveJournal a.entry xs = some (qs,k) ∧
    dom.keys = Leaf.Ledger.collect token (visits qs) ∧
    partitionOf (catalog dom) token p writer qs = some (count,malformed) ∧
    (count = 0 → malformed = 0 → ServiceReplay.Linked ((catalog dom).peer token ()) initial qs k)

theorem Catalogued.partitioned {d token books catalog initial xs p writer count}
    (cert : Catalogued d token books catalog initial)
    (input : Eligible d (ledgerKeys [token] books) xs)
    (checked : ((partition d xs token catalog p writer).map Prod.fst) = some count) :
    Partitioned d xs token catalog initial p writer count := by
  obtain ⟨a,qs,k,⟨_,ok⟩,rfl,ran,rfl,link⟩ := cert _ input
  simp only [partition,ran,bind,Option.bind,ok,↓reduceDIte] at checked
  obtain ⟨⟨_,m⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp checked
  refine ⟨_,_,_,_,m,rfl,ran,rfl,hit,?_⟩
  rintro rfl rfl
  apply link
  have pass := (Option.filter_eq_some_iff.mp hit).2
  simpa using pass

end FormalEVM.IR.Auto.Batch.JournalReplay
