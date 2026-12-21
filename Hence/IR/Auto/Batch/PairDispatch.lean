import Hence.IR.Auto.Batch.PairReceipts
import Hence.IR.Auto.Batch.LocalSeries

/-! A dispatcher with one partition across ordinary methods and binary-table
methods. Proof selection uses the original endpoint index. Misses and
malformed calls never require a storage key or peer assumption. -/
namespace Hence.IR.Auto.Batch.PairHistory
open EVM World.Execution DSL.Fixed FrameProof Coverage PairReceipts
set_option maxHeartbeats 1200000

variable {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
  {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
  {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
  {gs : List (Group σ)} {r w : List Nat} {live : LP.Scope}
  {j : State} {f : World.Frame} {a : σ} {o : Outcome}

def Ready (live : LP.Scope) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (safe : σ → Prop) (a : σ) (s : Storage.State) : Prop :=
  PairState.Represents live slots pairs a s ∧ s.Valid ∧ safe a ∧ ∀ x y, pairs a x y < modulus

theorem Ready.basic {s : Storage.State} (h : Ready live slots pairs safe a s) :
    Views.ready slots safe a s := ⟨h.1.1,h.2.1,h.2.2.1⟩

theorem Ready.same {s t : Storage.State} (h : Ready live slots pairs safe a s)
    (eq : t.current = s.current) : Ready live slots pairs safe a t :=
  ⟨h.1.same eq,by simpa only [Storage.State.Valid,eq] using h.2.1,h.2.2⟩

def Covers (ds : List (Endpoint σ)) (r w : List Nat) (live : LP.Scope) (f : World.Frame) :=
  ∀ d ∈ ds, Hit f d → Allows f d →
    (d ∈ pick ds r → Readable live f) ∧ (d ∈ pick ds w → Writable live d f)

def groups (gs : List (Group σ)) (r w : List Nat) :=
  ⟨r,.getter []⟩ :: ⟨w,.acknowledged (fun _ => True)⟩ :: gs

def Effects (events : List Event) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (ds : List (Endpoint σ)) (live : LP.Scope) (j : State) (a : σ) (f : World.Frame) (o : Outcome) :=
  (o.exit.success = false ∧ o.pending = j) ∨
  ∃ d ∈ ds, Hit f d ∧ Allows f d ∧ ¬Gate.locked j f.owner ∧
    ((Maintains (fun b => pairs b = pairs a) d ∧ Effect slots j f (Remote.program d a j f) o) ∨
      (Writable live d f ∧ Change events slots pairs d a j f o))

private theorem refuse {fee : Nat}
    (eq : ∀ gas, World.Execution.run j {f with gas} =
      if gas < fee then some ⟨j,.exception,0,[]⟩ else some ⟨j,.reverted [],gas-fee,[]⟩) :
    Charge j f j (.reverted []) fee fee := by
  refine ⟨Nat.le_refl _,fun gas => (eq gas).trans ?_⟩
  split <;> rfl

private theorem rollback {fee : Nat} (bill : Charge j f j (.reverted []) fee fee)
    (actual : World.Execution.run j f = some o) :
    Effects events slots pairs ds live j a f o := by
  rcases bill.current actual with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact .inl ⟨rfl,rfl⟩

/-- Foreign calls rely on the code actually entered by a callback, even if
    the current code executes elsewhere through DELEGATECALL. -/
theorem dispatchAt {guarded : Bool}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (policy : guarded = false → localRows gs = true)
    (unlocked : guarded = false → ¬ Gate.locked j f.owner)
    (image : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (host : guarded = true → localRows gs ≠ true →
      ∃ dest, Gate.Installed (j.ledger.code f.owner) dest)
    (pre : Ready live slots pairs safe a (project j f.owner))
    (scope : Covers ds r w live f) :
    Classification p ds (groups gs r w) slots j a f guarded ∧
    ∀ o, World.Execution.run j f = some o → Effects events slots pairs ds live j a f o := by
  obtain ⟨_,router⟩ := cert.routed
  by_cases busy : Gate.locked j f.owner
  · cases guarded
    · exact False.elim (unlocked rfl busy)
    have gate := GatedBucket.installed router.router
    rw [← image] at gate
    have bill : Charge j f j (.reverted []) 120 120 := by
      refine ⟨Nat.le_refl _,fun gas => ?_⟩
      exact gate.run_locked (f := {f with gas}) native busy
    exact ⟨.busy busy bill,fun _ => rollback bill⟩
  have free : j.ledger.state.transient f.owner 0 = 0 := Classical.byContradiction busy
  by_cases found : ∃ d ∈ ds, Hit f d
  case neg =>
    have miss := fun d (h : d ∈ ds) (eq : Hit f d) => found ⟨d,h,eq⟩
    have bill : Charge j f j (.reverted []) (GatedBucket.fee p f guarded + 5) (GatedBucket.fee p f guarded + 5) := by
      refine refuse fun gas => router.unknown (f := {f with gas}) image native free ?_
      intro header here
      obtain ⟨d,h,rfl⟩ := List.mem_map.mp here
      exact miss d h
    exact ⟨.unknown busy miss bill,fun _ => rollback bill⟩
  obtain ⟨d,mem,hit⟩ := found
  by_cases allow : Allows f d
  case neg =>
    have bill : Charge j f j (.reverted []) (FixedEntry.fee p f d.header guarded + 5)
        (FixedEntry.fee p f d.header guarded + 5) :=
      refuse fun gas => router.malformed (f := {f with gas}) image native free
        (List.mem_map_of_mem mem) hit allow
    exact ⟨.malformed busy mem hit allow bill,fun _ => rollback bill⟩
  rcases cert.coverage d mem with ⟨member,proof⟩ | ⟨member,proof⟩ | ⟨member,proof⟩
  · obtain ⟨g,hg,here,eager|⟨mode,noSpend,_,late⟩⟩ := proof
    case inr =>
      have ⟨paid,effect⟩ := PairReceipts.delayed late image native hit busy allow pre.1
        (pre.1.1.words pre.2.1 (Nat.le_trans (cert.disjoint a) (by decide))) pre.2.2.2 (by simp [noSpend])
      refine ⟨.selected busy mem hit allow (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))
        here (by rw [mode]; exact paid),fun o actual => ?_⟩
      exact .inr ⟨d,mem,hit,allow,busy,.inl ⟨cert.unchanged (pairs a) d member,effect o actual⟩⟩
    have link := eager.fromReady (cert.supplied g hg)
    have installed : g.mode.calls = true → ∃ dest, Gate.Installed (j.ledger.code f.owner) dest := by
      intro calls
      have nonlocal : localRows gs ≠ true := by
        intro localOnly
        have empty : g.indices = [] := by
          simpa [calls] using List.all_eq_true.mp localOnly g hg
        simp [pick,empty] at here
      exact host (by cases hh : guarded; exact (nonlocal (policy hh)).elim; rfl) nonlocal
    refine ⟨.selected busy mem hit allow (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))
      here (link.checkedIf image native installed hit busy allow pre.basic),fun o actual => ?_⟩
    exact .inr ⟨d,mem,hit,allow,busy,.inl ⟨cert.unchanged (pairs a) d member,
      link.effectIf image native installed hit busy allow pre.basic pre.1.1 actual⟩⟩
  · have ⟨paid,effect⟩ := PairReceipts.read proof image native hit busy allow pre.1 pre.2.2.2
      ((scope d mem hit allow).1 member)
    have same : Maintains (fun b => pairs b = pairs a) d := by
      have same : Maintains (fun b => pairs b = pairs a) (PairQuery.endpoint pairs d.header.name) :=
        Maintains.query
      rwa [proof.1] at same
    exact ⟨.selected busy mem hit allow (List.mem_cons_self) member paid,fun o actual =>
      .inr ⟨d,mem,hit,allow,busy,.inl ⟨same,effect o actual⟩⟩⟩
  · have active := (scope d mem hit allow).2 member
    have ⟨paid,effect⟩ := PairReceipts.write proof image native hit busy allow pre.1
      (pre.1.1.words pre.2.1 (Nat.le_trans (cert.disjoint a) (by decide))) pre.2.2.2 active
    exact ⟨.selected busy mem hit allow (List.mem_cons_of_mem _ List.mem_cons_self)
      member paid,fun o actual => .inr ⟨d,mem,hit,allow,busy,.inr ⟨active,effect o actual⟩⟩⟩

/-- External calls use the gate in the owner's runtime. For a local
    implementation the owner may be a proxy running DELEGATECALL. -/
theorem dispatchIn {guarded : Bool}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (policy : guarded = false → localRows gs = true)
    (unlocked : guarded = false → ¬ Gate.locked j f.owner)
    (image : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (direct : f.codeAt = f.owner ∨ localRows gs = true) (pre : Ready live slots pairs safe a (project j f.owner))
    (scope : Covers ds r w live f) :
    Classification p ds (groups gs r w) slots j a f guarded ∧
    ∀ o, World.Execution.run j f = some o → Effects events slots pairs ds live j a f o := by
  refine dispatchAt cert policy unlocked image native ?_ pre scope
  intro gated nonlocal
  obtain ⟨_,router⟩ := cert.routed
  exact ⟨_,by rw [← direct.resolve_right nonlocal,image]
              exact GatedBucket.installed (gated ▸ router.router)⟩

/-- A direct entry requires a free slot at this invocation and an exhaustive
    absence of remote actions, including callbacks through a sequence. -/
theorem dispatch {guarded : Bool}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (policy : guarded = false → localRows gs = true)
    (unlocked : guarded = false → ¬ Gate.locked j f.owner)
    (image : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (direct : f.codeAt = f.owner) (pre : Ready live slots pairs safe a (project j f.owner))
    (scope : Covers ds r w live f) :
    Classification p ds (groups gs r w) slots j a f guarded ∧
    ∀ o, World.Execution.run j f = some o → Effects events slots pairs ds live j a f o := by
  exact dispatchIn cert policy unlocked image native (.inl direct) pre scope

end Hence.IR.Auto.Batch.PairHistory
