import FormalEVM.IR.Auto.Batch.FixedActivation
import FormalEVM.IR.Auto.Batch.PairNetwork
import FormalEVM.IR.Auto.ServiceRootInputs
import FormalEVM.World.Watched

/-! Recover a local provider's entire prehistory, including direct transfers
and approvals before the client exists. The call list is derived from the
same inputs and exact CREATE image as the project receipt checker. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.Bootstrap
open World World.Execution Proof ServiceReplay
attribute [local irreducible] World.Execution.run project step

def entry (j : State) (t : Transaction) :=
  (setup t).enter j

variable {j k : State} {t : Transaction} {images : Images} {x : Address}
    {a : Outcome} {p : Process}

theorem callEffect (kind : t.deploy = none) (ok : checkTx images j t = .ok k) :
    ∃ o, World.Execution.run (entry j t) (setup t).frame = some o ∧ k = o.pending ∧
      o.observed.map child = t.children := by
  unfold checkTx checkUsing ordinary at ok
  simp only [kind,Except.bind,bind,Except.map,pure,throw,throwThe,MonadExceptOf.throw,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i result v path
  repeat' (split at path <;> try contradiction)
  cases path; cases ok
  rename_i ran _ trace _ _
  obtain ⟨o,actual,pair⟩ := Option.map_eq_some_iff.mp ran
  cases pair
  exact ⟨_,actual,rfl,by simpa using trace⟩

/-- Any first visit to the protected owner from a foreign frame also executes
    the protected address. DELEGATECALL retains its parent's owner. The
    observed addresses therefore suffice even across nested delegation. -/
private theorem awayTree (tree : Watched Executed j p a)
    (absent : ∀ v ∈ a.observed, v.frame.codeAt ≠ x)
    (away : p.env.owner ≠ x) (init : p.journal.ledger.state.current x = j.ledger.state.current x) :
    a.pending.ledger.state.current x = j.ledger.state.current x := by
  induction tree with
  | next move _ ih =>
    have h := Gate.localStep move
    exact ih absent (h.owner ▸ away)
      ((h.foreign _ away.symm).persistent.trans init)
  | halt stop =>
    simp only [close]; split <;> first | assumption | rfl
  | @enter j p t a b move _ _ _ rest child tail =>
    have call := Calls.entered (Gate.localEnter move).1
    obtain ⟨_,seen,_⟩ := rest.observations
    have branch : ∀ v ∈ (⟨t.msg.kind,t.child,b.exit,b.gasLeft⟩ :: b.observed),
        v.frame.codeAt ≠ x := by
      rw [seen] at absent
      exact fun _ m => absent _ (List.mem_append_left _ (List.mem_append_right _ m))
    have other : t.child.owner ≠ x := fun h => branch _ (.head _) (Gate.route call.dispatch away h)
    refine tail absent (by change t.suspended.env.owner ≠ x; rw [call.owner]; exact away) ?_
    change (b.finish t.suspended.journal).ledger.state.current x = _
    unfold Attempt.finish
    split
    · have entry := Gate.entry_frozen call (Gate.Intact.refl x p.journal.ledger).toFrozen
      exact (child (fun v m => branch v (.tail _ m)) other rfl).trans (entry.persistent.trans init)
    · rw [call.touch]
      exact init

theorem unvisited (kind : t.deploy = none) (ok : checkTx images j t = .ok k)
    (absent : t.children.all (fun c => c.target != x) = true) (away : t.target ≠ x) :
    k.ledger.state.current x = j.ledger.state.current x ∧ k.ledger.code = j.ledger.code := by
  obtain ⟨o,ran,rfl,h⟩ := callEffect kind ok
  obtain ⟨_,tree,code⟩ := watchRun (protect := Executed) (fun _ h => h) rfl ran
  rw [← h] at absent
  exact ⟨awayTree (x := x) (j := entry j t) tree
    (fun v m => bne_iff_ne.mp (List.all_eq_true.mp absent _ (List.mem_map_of_mem m))) away rfl,code⟩

theorem noChange (kind : t.deploy = none) (ok : checkTx images j t = .ok k)
    (empty : t.children = []) (away : t.target ≠ x) :
    k.ledger.state.current x = j.ledger.state.current x ∧ k.ledger.code = j.ledger.code :=
  unvisited kind ok (by simp [empty]) away

private theorem settled {u : State} (tree : Watched Executed u p a) :
    a.finish u = a.pending := by
  induction tree with
  | next _ _ ih => exact ih
  | halt _ => simp [close,Attempt.finish]; split <;> simp_all
  | enter _ _ _ _ _ _ ih => exact ih

/-- Allow arbitrary foreign interactions whose checked receipts exclude
    the protected address at every depth, including reverted calls. -/
def linear (x : Address) : List Transaction → Bool
  | [] => false
  | t :: ts =>
    match t.deploy with
    | some 0 => t.target != x
    | some (_+1) => t.target != x && linear x ts
    | none => (t.target == x || t.children.all (fun c => c.target != x)) && linear x ts

def before (x : Address) : List Transaction → List Frame
  | [] => []
  | t :: ts =>
    match t.deploy with
    | some 0 => []
    | some (_+1) => before x ts
    | none => if t.target = x then (setup t).frame :: before x ts else before x ts

def Open (fs : List Frame) (allowed : Domain) :=
  ∀ f ∈ fs, ∀ u, ¬ Gate.locked u f.owner → allowed u f

def Chain (x : Address) (code : Bytes) (st : EVM.Storage.State) (fs : List Frame)
    (current : Nat → Nat) : Prop :=
  ∃ qs, ∃ last : EVM.Storage.State, qs.map RecordedCall.frame = fs ∧ current = last.current ∧
    ∀ allowed, Open fs allowed → Recorded code x allowed st qs last

variable {ts : List Transaction} {d : Start} {code boot : Bytes}

theorem follow (found : locateFrom images j ts = some d) (checked : linear x ts = true)
    (installed : j.ledger.code x = code) {st : EVM.Storage.State}
    (initial : j.ledger.state.current x = st.current) :
    d.request.addr ≠ x ∧ d.peers.code x = code ∧
    Chain x code st (before x ts) (d.peers.state.current x) := by
  induction ts generalizing j st with
  | nil => contradiction
  | cons t ts ih =>
    rw [locateFrom] at found
    cases ok : checkTx images j t <;> rw [ok] at found <;> try contradiction
    simp only [linear,before] at checked ⊢
    cases kind : t.deploy with
    | some i =>
      cases i with
      | zero =>
        simp only [kind,beq_self_eq_true,↓reduceIte,Option.some.injEq] at found
        subst d
        simp [kind] at checked ⊢
        exact ⟨checked,installed,[],st,rfl,initial,fun _ _ => .nil⟩
      | succ i =>
        simp [kind] at found checked ⊢
        obtain ⟨_,_,_,_,_,_,rfl⟩ := Shield.createEffect kind ok
        apply ih found checked.2
        · exact (Creation.others (Ne.symm checked.1)).1.trans installed
        · simp only [Creation.activate,Opening.enter,ite_eq_right (Ne.symm checked.1),initial]
    | none =>
      simp [kind] at found checked ⊢
      split
      next same =>
        obtain ⟨o,ran,rfl,_⟩ := callEffect kind ok
        obtain ⟨exec,tree,codeEq⟩ := watchRun (protect := Executed) (fun _ h => h) rfl ran
        let recd : RecordedCall := ⟨entry j t,(setup t).frame,o,true⟩
        have stored : o.pending.ledger.state.current x = recd.after.current := by
          simp only [RecordedCall.after,recd,↓reduceIte,settled tree]
          rw [← same]; unfold project; rfl
        have nextCode := codeEq.trans (show (entry j t).ledger.code = j.ledger.code from rfl)
        obtain ⟨hx,img,qs,last,frames,now,prior⟩ :=
          ih found checked.2 ((congrFun nextCode _).trans installed) stored
        refine ⟨hx,img,recd::qs,last,by rw [List.map_cons,frames],now,?_⟩
        intro allowed valid
        refine .cons same ⟨rfl,?_,exec.supported⟩ (valid _ (.head _) _ (fun busy => busy rfl))
          ?_ ran (prior allowed (fun f m => valid f (.tail _ m)))
        · change j.ledger.code t.target = code
          rw [same,installed]
        · unfold RecordedCall.before project
          change j.ledger.state.current t.target = st.current
          rw [same,initial]
      next other =>
        obtain ⟨stable,codes⟩ := unvisited (x := x) kind ok
          (by simpa using checked.1.resolve_left other) other
        exact ih found checked.2 ((congrFun codes _).trans installed) (stable.trans initial)

/-- Find the selected constructor by its actual role and address. The same
    role may be instantiated at several addresses. -/
def starts (index : Nat) (x : Address) : List Transaction → Bool
  | [] => false
  | t :: ts =>
    match t.deploy with
    | some 0 => false
    | some (i+1) => if t.target = x then i+1 == index && linear x ts else starts index x ts
    | none => t.target != x && starts index x ts

/-- A receipt history from creation to the state used by the mixed network. -/
def Origin (boot code : Bytes) (x : Address) (fs : List Frame) (current : Nat → Nat) :=
  ∃ item : Bundle.Item, item.target = x ∧ Timed.FixedNetwork.Origin boot code item ∧
    Chain x code item.post fs current

theorem created {index : Nat} (found : locateFrom images j ts = some d)
    (chosen : starts index x ts = true) (img : images[index]? = some (boot,code)) :
    d.request.addr ≠ x ∧ d.peers.code x = code ∧
    Origin boot code x (before x ts) (d.peers.state.current x) := by
  induction ts generalizing j with
  | nil => contradiction
  | cons t ts ih =>
    rw [locateFrom] at found
    cases ok : checkTx images j t <;> rw [ok] at found <;> try contradiction
    simp only [starts,before] at chosen ⊢
    cases kind : t.deploy with
    | none =>
      simp [kind] at found chosen
      simpa [kind,chosen.1] using ih found chosen.2
    | some i =>
      cases i with
      | zero => simp [kind] at chosen
      | succ i =>
        simp [kind] at found chosen ⊢
        split at chosen
        next same =>
          obtain ⟨eq,clear⟩ := chosen
          obtain ⟨b,c,post,fee,slot,deploy,rfl⟩ := Shield.createEffect kind ok
          rw [eq,img] at slot
          cases slot
          subst x
          have placed := Creation.activated (addr := t.target) (code := code)
            (s := post) (peers := j.ledger) (opening := {})
          obtain ⟨other,installed,path⟩ := follow found clear placed.1 (st := post)
            (by simpa only [project] using placed.2)
          exact ⟨other,installed,⟨t.target,boot ++ t.input,code,t.limit,fee,post,t.access⟩,rfl,
            ⟨Shield.request t,t.input,rfl,rfl,deploy,rfl⟩,path⟩
        next => exact ih found chosen

end FormalEVM.IR.Auto.Batch.ProjectReplay.Bootstrap
