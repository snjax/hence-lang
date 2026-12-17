import FormalEVM.IR.Auto.Batch.JournalPrefix
import FormalEVM.IR.Auto.Batch.JournalPreserve
import FormalEVM.IR.Auto.Batch.ProtectedEntry

/-! A client can receive an exclusive role from a provider during setup.
    Check all public methods, all nested selectors reachable from the client,
    and the dynamic writer against one field. Neither the calldata nor the
    sender is restricted on nested frames. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay ProjectReplay
attribute [local irreducible] World.Execution.run Creation.run project
set_option maxHeartbeats 500000

variable {scope : Type} {p : Dynamic.TextSource scope} {field : String}
  {token : Address} {catalog : Catalogs} {initial : DSL.State}
  {accepts : ExceptionSet} {d : Option Deployment} {hs : List DSL.Fixed.Header}

def protectedRole (p : Dynamic.TextSource scope) (field : String)
    (entries hs : List DSL.Fixed.Header) : Bool :=
  protectedHeaders p.program.runtime field entries entries true &&
  protectedHeaders p.program.runtime field entries hs false &&
  p.program.runtime.protects field p.action.method.name false

private theorem textPreserves {q : RecordedCall} {s t : DSL.State}
    (ok : p.program.runtime.protects field p.action.method.name false = true)
    (post : Authored p s q t) : t (.scalar field) = s (.scalar field) := by
  have next := post.2
  unfold TextStep at next
  split at next
  · obtain ⟨_,_,_,_,_,_,_,write⟩ := next
    unfold DSL.Bounded.Program.write at write
    split at write
    · exact congrFun write.2.2 _
    · exact DSL.Contract.protected_eq ok (by simp) write
  · exact congrFun next.2 _

private theorem rolePreserved {domain : Leaf.Ledger.Domain} {s t : DSL.State}
    {qs : List RecordedCall} {owner : Address} {rejection : Rejects catalog accepts}
    (sequence : Extended (Leaf.Ledger.peerWithMiss (catalog domain) token () (rejection domain))
      accepts (Authored p) s qs t)
    (spec : (catalog domain).profile.spec = p.program.runtime)
    (ok : protectedRole p field (catalog domain).entries hs = true)
    (start : s (.scalar field) = owner.val)
    (roots : ∀ q ∈ qs, q.frame.owner = token → q.frame.sender ≠ owner)
    (edges : ∀ q ∈ qs, q.frame.owner ≠ token → ∀ x ∈ q.receipt.observed, checkedFrame token hs x.frame) :
    t (.scalar field) = owner.val := by
  simp only [protectedRole,Bool.and_eq_true] at ok
  obtain ⟨⟨direct,indirect⟩,writer⟩ := ok
  rw [← spec] at direct indirect
  refine sequence.preserve (fun a => a (.scalar field) = owner.val) start ?_ ?_ ?_
  · intro q m own a b post pin
    rcases post with applied | missed
    · have hit : allows (catalog domain).entries q.frame := by
        obtain ⟨h,entry,matchH,_⟩ := applied
        exact ⟨h,entry,matchH⟩
      exact (protectedEntry direct hit
        (fun _ same => roots q m own (Fin.ext (same.trans pin))) applied).trans pin
    · exact missed.2.2.symm ▸ pin
  · intro q m away x mem own j o a b post pin
    rcases post with applied | missed
    · exact (protectedEntry indirect (edges q m away x mem own) (by simp) applied).trans pin
    · exact missed.2.2.symm ▸ pin
  · intro q _ a b post pin
    exact (textPreserves writer post).trans pin

/-- The setup request is executed against the constructor ledger. A discarded
    or failed call cannot establish the initial binding. -/
def handoff (a : Deployment) (token : Address) (key : Nat) (i : Request) : Bool :=
  direct a [i] && i.keep && i.frame.owner == token && decide (i.payable a.entry) &&
    (World.Execution.run (i.credit a.entry) i.frame).any fun o =>
      o.exit.success && (project o.pending token).current key == a.client.target.val

/-- Do not require a successful EVM run. Inspect debits only up to the first
    missing receipt and require its request to be payable too. Frame-only
    zero-value inputs need no inspection. -/
def affordable (j : State) (xs : List Request) : Bool :=
  xs.all (fun r => r.frame.value == 0 && r.fee.isNone) ||
    let (qs,k) := inspect j xs
    xs[qs.length]?.all fun r => decide (r.payable k)

private theorem affordable.payable {j k : State} {xs : List Request}
    {qs : List RecordedCall} {i : Request}
    (h : affordable j xs = true) (seen : inspect j xs = (qs,k))
    (found : xs[qs.length]? = some i) : i.payable k := by
  unfold affordable at h
  rcases Bool.or_eq_true_iff.mp h with fast|slow
  · apply Request.free.payable
    simpa [Request.free] using List.all_eq_true.mp fast i (List.mem_of_getElem? found)
  · rw [seen] at slow
    dsimp only at slow
    rw [found] at slow
    exact of_decide_eq_true slow

def afterHandoff (a : Deployment) (token : Address) (first : Request) (xs : List Request) : Bool :=
  direct a xs && xs.all (fun i => i.frame.owner != token || i.frame.sender != a.client.target) &&
    affordable a.entry (first::xs)

/-- The sole alternative to a whole execution is a concrete collision of
    distinct provider keys reached in its executed prefix. -/
def StableRole (d : Option Deployment) (token : Address) (key : Nat) : Prop :=
  ∃ a, d = some a ∧ ∀ i xs, handoff a token key i = true → afterHandoff a token i xs = true →
    let (qs,k) := inspect a.entry (i::xs)
    let keys := Leaf.Ledger.collect token (visits qs)
    if Leaf.Ledger.separated keys then
      driveJournal a.entry (i::xs) = some (qs,k) ∧ (project k token).current key = a.client.target.val
    else ∃ x ∈ keys, ∃ y ∈ keys, LP.limit x.1 x.2 = LP.limit y.1 y.2 ∧ x ≠ y

def handoffConfirmed (d : Option Deployment) (token : Address) (key : Nat) (xs : List Request) : Bool :=
  d.any fun a => xs.head?.any (handoff a token key)

private theorem recordedSenders {j k : State} {xs : List Request} {qs : List RecordedCall}
    {owner : Address} (played : driveJournal j xs = some (qs,k))
    (away : ∀ i ∈ xs, i.frame.owner = token → i.frame.sender ≠ owner) :
    ∀ q ∈ qs, q.frame.owner = token → q.frame.sender ≠ owner := by
  intro q mem
  have inside : (q.frame,q.keep) ∈ qs.map (fun v => (v.frame,v.keep)) := List.mem_map.mpr ⟨q,mem,rfl⟩
  rw [ServiceRoots.journalOrder played] at inside
  obtain ⟨i,m,same⟩ := List.mem_map.mp inside
  rw [← (Prod.mk.inj same).1]
  exact away i m

theorem stableRole {rejection : Rejects catalog accepts} {layout : Dynamic.TextLayout}
    (probe : Diagnosed d token accepts p.key)
    (history : PrefixHistory d token catalog initial p accepts rejection)
    (total : ExceptTotal d token accepts)
    (foreign : ForeignEntries d token hs)
    (binding : p.Bound layout)
    (ident : ∀ s, p.target s = s (.scalar field))
    (live : Leaf.Ledger.Domain → scope)
    (repr : ∀ dom s st, (catalog dom).profile.repr () s st ↔ p.valid s ∧ p.rep (live dom) st s)
    (entries : ∀ dom, (catalog dom).entries = Leaf.Ledger.headers catalog)
    (pass : protectedRole p field (Leaf.Ledger.headers catalog) hs = true) :
    StableRole d token p.key := by
  obtain ⟨a,image,diagnose⟩ := probe
  obtain ⟨b,start,author⟩ := history
  cases Option.some.inj (start.symm.trans image)
  refine ⟨a,image,?_⟩
  intro i xs head rest
  simp only [handoff,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,decide_eq_true_eq] at head
  obtain ⟨⟨⟨⟨single,keep⟩,_⟩,pay⟩,o,ran,success,slot⟩ := head
  obtain ⟨suffix,funds⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨tail,callers⟩ := Bool.and_eq_true_iff.mp suffix
  have safe := direct.iff.mp single i (.head _)
  have inputs : direct a (i::xs) = true := direct.iff.mpr (by
    intro r m
    rcases List.mem_cons.mp m with rfl|h
    · exact safe
    · exact direct.iff.mp tail _ h)
  obtain ⟨qs,k,seen,ok,played,stop⟩ := diagnose _ inputs
  have paid := @affordable.payable a.entry k (i::xs) qs
  have atStop := fun {i} found => paid (i := i) funds seen found
  have details := author _ inputs
  rw [seen] at details ⊢
  rw [inspect,ite_eq_right (fun h => h pay),ran] at seen
  cases obs : inspect (i.settle a.entry o) xs with
  | mk rs z =>
    dsimp only at seen
    rw [obs] at seen
    cases seen
    dsimp only at details ⊢
    split
    next separated =>
      have model := details.2.2
      unfold AuthoredHistory at model
      dsimp only at model
      rw [ite_eq_left separated] at model
      obtain ⟨dom,_,spec,t,seq,last⟩ := model
      have prefixOk := (Bool.and_eq_true_iff.mp ok).1
      have fit := ServiceRoots.Admits.of_run played (direct.iff.mp prefixOk)
      have allowed := foreign a image _ _ _ prefixOk fit played
      obtain ⟨u,_,ready,seq⟩ := seq.tailReady
      have role {j : State} {s : DSL.State}
          (h : (Leaf.Ledger.peerWithMiss (catalog dom) token () (rejection dom)).ready j s) :
          (project j token).current p.key = s (.scalar field) :=
        (binding.stored ((repr dom _ _).mp h.2.2).2).trans (ident s)
      have first : u (.scalar field) = a.client.target.val := by
        have init := role ready
        simp only [Request.record,keep,success,Bool.and_self,ite_true] at init
        exact init.symm.trans slot
      have away : ∀ q ∈ rs, q.frame.owner = token → q.frame.sender ≠ a.client.target := by
        have suffix := inspect.sound obs
        obtain ⟨ys,_,eq,played,_⟩ := suffix
        apply recordedSenders played
        intro r mem own
        have h := List.all_eq_true.mp callers r (eq.symm ▸ List.mem_append_left _ mem)
        simpa [own] using h
      have bound := rolePreserved seq spec (by rw [entries]; exact pass) first away
        (fun q m => allowed q (.tail _ m))
      have endSlot := (role last).trans bound
      refine ⟨?_,endSlot⟩
      suffices size : (i::xs).length ≤ (i.record a.entry o :: rs).length by
        rw [List.take_of_length_le size] at played
        exact played
      apply Nat.le_of_not_gt
      intro shorter
      have found := List.getElem?_eq_getElem shorter
      obtain ⟨failure,_,different⟩ := (stop _ found).2 (atStop found)
      have req := direct.iff.mp inputs _ (List.mem_of_getElem? found)
      have only := total a image _ _ _ prefixOk played _ (direct.iff.mpr (by
        intro r m
        cases List.mem_singleton.mp m
        exact req)) failure
      apply different only.1 only.2
      unfold project at endSlot ⊢
      rw [Request.slots]
      exact endSlot
    next bad => exact PairScope.conflict (Bool.eq_false_iff.mpr bad)

end FormalEVM.IR.Auto.Batch.JournalReplay
