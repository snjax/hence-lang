import FormalEVM.IR.Auto.Batch.PairNet
import FormalEVM.IR.Auto.Batch.PairOrigin

/-! Interpret the token transcript against persistent storage, from the
opening of each invocation to the actual receipt. The two images of a
market may have different layouts and different entry policies. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open EVM DSL.Fixed World.Execution FrameProof Coverage Timed Timed.Calls PairHistory

def value (base : Nat) (j : State) (token : World.Address) (who : Nat) :=
  j.ledger.state.current token (base + who)

def Recorded (base : Nat) (opening closing : State) (caller token : World.Address) (tr : Transcript) :=
  (∀ e ∈ tr, Leg e) → ∀ who : World.Address, FlowBalance caller token who.val tr
    (value base opening token who.val) (value base closing token who.val)

def Used (token : World.Address) (tr : Transcript) :=
  ∃ e ∈ tr, e.1.target = token.val

inductive Archive (caller : World.Address) (images : Remote.Images) (code : Bytes) (base : Nat) :
    State → List Outcome → List (List Calls.Visit) → Prop
  | nil {j} : Archive caller images code base j [] []
  | cons {j o vs receipts chunks}
      (paid : o.exit.success = true → ∀ token, images token = code →
        Used token (vs.map Calls.Visit.entryValue) →
        Recorded base j o.pending caller token (vs.map Calls.Visit.entryValue))
      (failed : o.exit.success = false → o.pending.ledger.state.current = j.ledger.state.current)
      (tail : Archive caller images code base o.pending receipts chunks) :
      Archive caller images code base j (o :: receipts) (vs :: chunks)

variable {guarded : Bool} {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
  {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
  {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
  {gs : List (Group σ)} {r w : List Nat} {P : Remote.EffectLaw} {book : σ → Nat → Nat}
  {caller token : World.Address} {images : Remote.Images} {j final : State} {o : Outcome}
  {vs : List Calls.Visit} {obs : List Observation} {calls : List Invocation}
  {receipts : List Outcome} {chunks : List (List Calls.Visit)} {base : Nat}

private theorem observed (scan : Scan P images caller o j obs vs)
    (used : Used token (vs.map Calls.Visit.entryValue)) : ∃ v ∈ vs, v.frame.owner = token := by
  induction scan with
  | done => simp [Used] at used
  | @step _ _ req entry f out _ _ child _ _ _ _ ih =>
    obtain ⟨e,mem,eq⟩ := used
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_,List.mem_cons_self,Fin.ext (by rw [← child.direct,← child.target]; exact eq)⟩
    obtain ⟨v,h,owner⟩ := ih ⟨e,rest,eq⟩
    exact ⟨v,List.mem_cons_of_mem _ h,owner⟩

private theorem archive {scope : World.Address → LP.Scope} {peers : Peers} {b last}
    (layout : Physical book slots base)
    (netted : Matches book guarded code slots pairs p events ds gs r w P)
    (path : Timeline P caller calls j receipts final chunks)
    (record : StatementsBy (AtEntry guarded code slots pairs safe caller images peers scope)
      (ChangeAt guarded code slots pairs p events ds gs r w) receipts chunks b last)
    (start : AtEntry guarded code slots pairs safe caller images peers scope j b)
    (installed : j.ledger.code = images) (cover : ∀ x, reached chunks x → peers x) :
    Archive caller images code base j receipts chunks := by
  induction path generalizing b with
  | nil => exact .nil
  | @cons i rest j o rs endState vs tail direct ran scan rollback _ ih =>
    cases record with
    | cons within post more =>
      have entry : (i.enter j).ledger.code = images := by
        unfold Invocation.enter
        split <;> exact installed
      have stable := (watchRun (protect := Executed) (fun _ h => h) entry ran).2.2
      refine .cons ?_ ?_ (ih more post stable ?_)
      · intro success x image used legs who
        obtain ⟨v,mem,own⟩ := observed scan used
        have seen := cover x ⟨vs,List.mem_cons_self,v,mem,own⟩
        simp only [settle,success,ite_true] at post
        rw [entry] at scan
        have read := layout _ _ (start x seen image).2.2.1.1 who.val who.isLt
        have write := layout _ _ (post x seen image).2.2.1.1 who.val who.isLt
        have h := netted scan within x image legs who.val
        rw [← read,← write] at h
        exact h
      · intro fail
        rw [rollback fail]
        unfold Invocation.enter
        split <;> rfl
      · rintro x ⟨ws,member,found⟩
        exact cover x ⟨ws,List.mem_cons_of_mem _ member,found⟩

def ProvenanceWith (extra : World.Address → List PairScope.Key)
    (boot code : Bytes) (ds : List (Endpoint σ)) (r w : List Nat)
    (caller : World.Address) (j : State) (chunks : List (List Calls.Visit)) :=
  let keys := fun x => PairScope.scope (visitedKeys ds r w chunks extra x)
  (∀ x, j.ledger.code x = code → LP.Separate (keys x)) ∧
  (∀ x, reached chunks x → j.ledger.code x = code → Origin boot ds r w caller j x (keys x))

def Provenance (boot code : Bytes) (ds : List (Endpoint σ)) (r w : List Nat)
    (caller : World.Address) (j : State) (chunks : List (List Calls.Visit)) :=
  ProvenanceWith (fun _ => []) boot code ds r w caller j chunks

def AuditedWith (extra : World.Address → List PairScope.Key)
    (boot code : Bytes) (ds : List (Endpoint σ)) (r w : List Nat)
    (P : Remote.EffectLaw) (base : Nat) :=
  ∀ ⦃caller calls receipts final chunks⦄ (runtime : Bytes) (s : Storage.State)
      (peers : World.Calls.Ledger Accounts) (op : Opening),
    let j := Creation.activate caller runtime s peers op
    Timeline P caller calls j receipts final chunks →
    ProvenanceWith extra boot code ds r w caller j chunks →
    Archive caller j.ledger.code code base j receipts chunks

def Audited (boot code : Bytes) (ds : List (Endpoint σ)) (r w : List Nat)
    (P : Remote.EffectLaw) (base : Nat) :=
  AuditedWith (fun _ => []) boot code ds r w P base

theorem auditWith (extra : World.Address → List PairScope.Key)
    (layout : Physical book slots base)
    (netted : Matches book guarded code slots pairs p events ds gs r w P)
    (history : if guarded then FromHistory boot code plan ctor slots pairs safe p events ds gs r w P
        else FromActivation boot code plan ctor slots pairs safe p events ds gs r w P) :
    AuditedWith extra boot code ds r w P base := by
  intro caller calls receipts final chunks runtime s peers op j path setup
  have data : AccountsFor guarded boot code plan ctor slots pairs safe p events ds gs r w
      caller j receipts final chunks := by
    cases guarded
    · exact history runtime s peers op path
    · exact history path
  obtain ⟨_,_,start,_,steps,_⟩ := data extra setup.1 setup.2
  exact archive layout netted path steps start rfl (fun _ h => h)

theorem audit (layout : Physical book slots base)
    (netted : Matches book guarded code slots pairs p events ds gs r w P)
    (history : if guarded then FromHistory boot code plan ctor slots pairs safe p events ds gs r w P
        else FromActivation boot code plan ctor slots pairs safe p events ds gs r w P) :
    Audited boot code ds r w P base :=
  auditWith (fun _ => []) layout netted history

end FormalEVM.IR.Auto.Batch.Asset
