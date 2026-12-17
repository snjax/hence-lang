import FormalEVM.IR.Auto.ServiceRoots
import FormalEVM.World.CodeProbe

/-! Project interleaved service requests onto the outermost entries of
one installed storage owner. Direct requests retain their keep bits.
A foreign subtree contributes entries only if all enclosing frames commit.
Once control reaches the selected owner its own certificate covers the
entire subtree, including callbacks and any failed effects. -/
namespace FormalEVM.IR.Auto.ServiceReplay.ServiceRoots.Projection
open World World.Execution Proof
attribute [local irreducible] run project step

def Children (owner : Address) (allowed : Domain) (qs : List RecordedCall) : Prop :=
  ∀ q ∈ qs, q.frame.owner ≠ owner → q.keep = true → q.receipt.exit.success = true →
    ∀ {j : State} {f : Frame}, f.owner = owner → f.codeAt = f.owner →
      Coverage.Descendant q.entry q.frame j f → allowed j f

/-- An ordered traversal of a successful foreign frame, stopping at the first
    entry into the target. The continuation always uses the actual child
    outcome, even when the traversal drops a reverted foreign subtree. -/
inductive Visits (owner : Address) : State → Process → Outcome → List RecordedCall → Prop where
  | halt {j p e left} : step p = .halt e left → Visits owner j p (close j p e left) []
  | next {j p r a calls} : step p = .next r → Visits owner j r a calls → Visits owner j p a calls
  | hit {j p t b a rest} : step p = .enter t → run t.entry t.child = some b →
      t.child.owner = owner → Visits owner j (resume t b) a rest →
      Visits owner j p a (⟨t.entry,t.child,b,true⟩ :: rest)
  | revert {j p t b a rest} : step p = .enter t → run t.entry t.child = some b →
      t.child.owner ≠ owner → b.exit.success = false → Visits owner j (resume t b) a rest →
      Visits owner j p a rest
  | descend {j p t b a front rest} : step p = .enter t → run t.entry t.child = some b →
      t.child.owner ≠ owner → b.exit.success = true →
      Visits owner t.entry (start t.entry t.child) b front → Visits owner j (resume t b) a rest →
      Visits owner j p a (front ++ rest)

inductive Extracts (owner : Address) : List RecordedCall → List RecordedCall → Prop where
  | nil : Extracts owner [] []
  | own {q qs rest} : q.frame.owner = owner → Extracts owner qs rest →
      Extracts owner (q :: qs) (q :: rest)
  | skip {q qs rest} : q.frame.owner ≠ owner → (q.keep && q.receipt.exit.success) = false →
      Extracts owner qs rest → Extracts owner (q :: qs) rest
  | via {q qs front rest} : q.frame.owner ≠ owner → q.keep = true → q.receipt.exit.success = true →
      Visits owner q.entry (start q.entry q.frame) q.receipt front → Extracts owner qs rest →
      Extracts owner (q :: qs) (front ++ rest)

variable {owner : Address} {qs calls : List RecordedCall} {d : Bundle.Item} {ds : List Bundle.Item}
  {allowed : Domain} {j k : State} {inputs : List Request}

theorem Extracts.direct {q : RecordedCall} (h : Extracts owner qs calls)
    (mem : q ∈ qs) (own : q.frame.owner = owner) : q ∈ calls := by
  induction h with
  | nil => contradiction
  | own _ _ ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact .head _
    · exact .tail _ (ih m)
  | skip other _ _ ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · contradiction
    · exact ih m
  | via other _ _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · contradiction
    · exact List.mem_append_right _ (ih m)

/-- Splice via persistent slots only. A child and its next sibling may have
    different ETH, refund, log and warm-state snapshots. -/
private def Segment (d : Bundle.Item) (allowed : Domain) (a : Nat → Nat)
    (calls : List RecordedCall) (b : Nat → Nat) :=
  ∀ st : EVM.Storage.State, a = st.current → ∃ last,
    Recorded d.image d.target allowed st calls last ∧ b = last.current

private theorem append {st mid last : EVM.Storage.State}
    (first : Recorded d.image d.target allowed st calls mid)
    (rest : Recorded d.image d.target allowed mid qs last) :
    Recorded d.image d.target allowed st (calls ++ qs) last := by
  induction first with
  | nil => exact rest
  | cons own img ok eq ran _ ih => exact .cons own img ok eq ran (ih rest)

private theorem walk {q : RecordedCall} {p : Process} {a : Outcome}
    (tree : Watched (Bundle.Applies ds) j p a)
    (member : d ∈ ds) (admit : Children d.target allowed qs)
    (mem : q ∈ qs) (other : q.frame.owner ≠ d.target)
    (keep : q.keep = true) (ok : q.receipt.exit.success = true)
    (away : p.env.owner ≠ d.target) (success : a.exit.success = true)
    (reached : ∃ g, Coverage.Descendant q.entry q.frame j g ∧ Coverage.Reached (start j g) p) :
    ∃ calls, Visits d.target j p a calls ∧ Segment d allowed
      (p.journal.ledger.state.current d.target) calls (a.pending.ledger.state.current d.target) := by
  induction tree with
  | next move _ ih =>
    obtain ⟨g,node,path⟩ := reached
    have change := Gate.localStep move
    obtain ⟨calls,visits,tail⟩ := ih (change.owner ▸ away) success ⟨g,node,path.next move⟩
    exact ⟨calls,.next move visits,fun st h => tail st ((change.foreign _ away.symm).persistent.trans h)⟩
  | halt stop =>
    refine ⟨[],.halt stop,fun st h => ⟨st,.nil,?_⟩⟩
    simp only [close] at success ⊢
    simpa [success] using h
  | @enter j p t a b move ran linked _ _ ih ih' =>
    obtain ⟨g,node,path⟩ := reached
    have visit := node.enter path move
    have call := Calls.entered (Gate.localEnter move).1
    obtain ⟨_,drive⟩ := ran.ran
    have actual := Coverage.Probe.completed ran.supported drive
    obtain ⟨rest,cont,tail⟩ := ih'
      (by change t.suspended.env.owner ≠ d.target; rw [call.owner]; exact away)
      success ⟨g,node,path.returned move actual⟩
    have entry := (Gate.entry_frozen call (Gate.Intact.refl d.target p.journal.ledger).toFrozen).persistent
    by_cases here : t.child.owner = d.target
    · have route := Gate.route call.dispatch away here
      have image : Installed d.image t.entry t.child :=
        ⟨route.trans here.symm,by rw [route,linked.1 d member],ran.supported⟩
      have fit := admit q mem other keep ok here image.direct visit
      let r : RecordedCall := ⟨t.entry,t.child,b,true⟩
      refine ⟨r :: rest,.hit move actual here cont,?_⟩
      intro st h
      have next : (resume t b).journal.ledger.state.current d.target = r.after.current := by
        simp only [r,RecordedCall.after,project,ite_true]
        change (b.finish t.suspended.journal).ledger.state.current d.target =
          (b.finish t.entry).ledger.state.current t.child.owner
        rw [here]
        unfold Attempt.finish
        split
        · rfl
        · rw [call.touch]; exact entry.symm
      obtain ⟨last,record,final⟩ := tail r.after next
      exact ⟨last,.cons here image fit (by simp [r,RecordedCall.before,project,here,entry,h]) actual record, final⟩
    cases good : b.exit.success with
    | false =>
      refine ⟨rest,.revert move actual here good cont,fun st h => tail st ?_⟩
      change (b.finish t.suspended.journal).ledger.state.current d.target = _
      simp [Attempt.finish,good,call.touch]
      exact h
    | true =>
      obtain ⟨front,visits,first⟩ := ih here good ⟨_,visit,.start⟩
      refine ⟨front ++ rest,.descend move actual here good visits cont,?_⟩
      intro st h
      obtain ⟨mid,record,slots⟩ := first st (entry.trans h)
      have next : (resume t b).journal.ledger.state.current d.target = mid.current := by
        change (b.finish t.suspended.journal).ledger.state.current d.target = _
        simp [Attempt.finish,good,slots]
      obtain ⟨last,more,final⟩ := tail mid next
      exact ⟨last,append (d := d) record more,final⟩

private theorem build {st : EVM.Storage.State} (member : d ∈ ds)
    (initial : j.ledger.state.current d.target = st.current)
    (seen : ServiceNetwork.Observed ds qs k) (played : driveJournal j inputs = some (qs,k))
    (own : ∀ q ∈ qs, q.frame.owner = d.target →
      q.frame.codeAt = q.frame.owner ∧ allowed q.entry q.frame)
    (children : Children d.target allowed qs) :
    ∃ calls last, Extracts d.target qs calls ∧ Recorded d.image d.target allowed st calls last ∧
      k.ledger.state.current d.target = last.current := by
  induction inputs generalizing j qs st with
  | nil =>
    cases Option.some.inj played
    exact ⟨[],st,.nil,.nil,initial⟩
  | cons i rest ih =>
    rw [driveJournal] at played
    split at played
    · contradiction
    obtain ⟨o,actual,tail⟩ := Option.bind_eq_some_iff.mp played
    obtain ⟨⟨rs,z⟩,more,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj eq
    have next := fun {u : EVM.Storage.State}
        (slots : (i.settle j o).ledger.state.current d.target = u.current) =>
      ih slots ⟨seen.1,fun _ m => seen.2 _ (.tail _ m)⟩ more
        (fun _ m => own _ (.tail _ m)) (fun _ m => children _ (.tail _ m))
    obtain ⟨linked,tree⟩ := seen.2 _ (.head _)
    by_cases here : i.frame.owner = d.target
    · obtain ⟨direct,admit⟩ := own _ (.head _) here
      have exec := (watchRun (protect := Executed) (fun _ h => h) rfl actual).1
      have image : Installed d.image (i.credit j) i.frame :=
        ⟨direct,by rw [show i.frame.codeAt = d.target from direct.trans here]; exact linked.1 d member,
          exec.supported⟩
      obtain ⟨calls,last,proj,record,slots⟩ := next (u := (i.record j o).after)
        (here ▸ (i.stored j o).symm)
      exact ⟨_,_,.own here proj,.cons here image admit
        (by simp [RecordedCall.before,Request.record,project,i.slots,here,initial]) actual record,slots⟩
    cases committed : i.keep && o.exit.success with
    | false =>
      have unchanged : (i.settle j o).ledger.state.current d.target = st.current := by
        rw [(i.settled j o).2]
        cases keep : i.keep <;> simp [keep,Attempt.finish,(i.opened j).2,initial] at committed ⊢
        simp [committed,(i.opened j).2,initial]
      obtain ⟨calls,last,proj,record,slots⟩ := next (u := st) unchanged
      exact ⟨calls,last,.skip here committed proj,record,slots⟩
    | true =>
      obtain ⟨keep,ok⟩ := Bool.and_eq_true_iff.mp committed
      obtain ⟨front,visits,segment⟩ := walk tree member children (.head _) here keep ok here ok
        ⟨_,.root,.start⟩
      obtain ⟨mid,first,slots⟩ := segment st ((congrFun (i.slots j) _).trans initial)
      have saved : (i.settle j o).ledger.state.current d.target = mid.current := by
        rw [(i.settled j o).2]
        simp [keep,Attempt.finish,ok]
        exact slots
      obtain ⟨calls,last,proj,record,final⟩ := next (u := mid) saved
      exact ⟨front ++ calls,last,.via here keep ok visits proj,append (d := d) first record,final⟩

/-- A deployed item's ordinary single-service history rule can consume the
    result directly. No stability assumption on calls to other roots is needed. -/
theorem recorded (member : d ∈ ds)
    (initial : j.ledger.state.current d.target = d.post.current)
    (seen : ServiceNetwork.Observed ds qs k) (played : driveJournal j inputs = some (qs,k))
    (own : ∀ q ∈ qs, q.frame.owner = d.target →
      q.frame.codeAt = q.frame.owner ∧ allowed q.entry q.frame)
    (children : Children d.target allowed qs) :
    ∃ calls last, Extracts d.target qs calls ∧ Recorded d.image d.target allowed d.post calls last ∧
      k.ledger.state.current d.target = last.current :=
  build member initial seen played own children

end FormalEVM.IR.Auto.ServiceReplay.ServiceRoots.Projection
