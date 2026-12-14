import token.Invariants
import token.Refine
import token.Direct
import dispatch.Classification

namespace Fixed
set_option maxHeartbeats 2000000

-- The generic dispatcher can disregard scratch MSTOREs for some other
-- contracts. None occurs in any entry range in this token.
theorem entry_clean : Dispatch.erc20.im.all (fun (pc,xs) =>
    (pc == 0 || live.targets.contains pc) && !xs.contains 0x52) = true := by decide +kernel

structure Artifact : Prop where
  size : runtime.length = 999 ∧ creation.length = 1100
  installed : (creation.drop 101).take 999 = runtime
  entryBytes : Dispatch.erc20.im.all (fun (i,xs) =>
    (runtime.drop i).take xs.length == xs) = true
  entryFrames : Dispatch.erc20.im.all (fun (pc,xs) =>
    (pc == 0 || live.targets.contains pc) && !xs.contains 0x52) = true

theorem artifact : Artifact := ⟨by decide +kernel, copied, linked, entry_clean⟩

structure State (h : Hash) (u : List Nat) (st : Store) (b : Book) : Prop where
  valid : Well u b
  rep : Represents h u st b

def minted (sender : Nat) : Book := put (fun _ => 0) (.balance sender) ERC20.supply
def initial (h : Hash) (sender : Nat) := put (fun _ => 0) (B h sender) ERC20.supply

theorem deploy_zero (h : Hash) (self value : Nat) :
    deploy h self 0 value = .revert (bad invalidReceiver) := by
  rw [deploy_raw]; rfl

variable {h : Hash} {u : List Nat} {sender : Nat} {e : Env} {b : Book} {st : Store}

theorem constructor_ok (nd : u.Nodup) (sep : Separated h u) (hs : sender ∈ u) (nz : sender ≠ 0)
    (self value : Nat) :
    deploy h self sender value =
      .ok runtime (event self transferTopic 0 sender ERC20.supply) (initial h sender) ∧
    State h u (initial h sender) (minted sender) := by
  constructor
  · rw [deploy_raw,copied]; simp [Dispatch.flag,nz,initial]
  · exact ⟨init_well nd hs nz,rep_put sep (fun _ _ => rfl) (q := .balance sender) hs _⟩

theorem reject (e : Env) (st : Store) (badInput : ¬Dispatch.classified Dispatch.erc20.plan e.input) :
    run e st = .revert [] := by
  rw [direct,call,(Dispatch.reject_iff Dispatch.erc20.certified _).mpr badInput]

def Out.success : Out → Prop
  | .ok _ _ _ => True
  | _ => False

theorem after_eq (h : Hash) (st : Store) (r : Reply) :
    (realize h st r).after st = commit (key h) st r.changes := by cases r <;> rfl

theorem success_eq (h : Hash) (st : Store) (r : Reply) :
    (realize h st r).success ↔ r.success := by cases r <;> rfl

theorem unique_book {b' : Book} (a : State h u st b) (a' : State h u st b') : b = b' := by
  funext i
  by_cases hi : used u i
  · exact (a.rep _ hi).symm.trans (a'.rep _ hi)
  · exact (a.valid.outside _ hi).trans (a'.valid.outside _ hi).symm

def result (e : Env) (b : Book) := spec e b (decode e.input)

-- The RHS of 'exact_action' observes only the actual result and final store.
-- Its abstract post-state is universally quantified, not selected by the VM.
structure Verified (u : List Nat) (e : Env) (st : Store) (b : Book) : Prop where
  exact_bytes : run e st = realize e.hash st (result e b)
  terminates : run e st ≠ .invalid
  next_state : State e.hash u ((run e st).after st) ((result e b).next b)
  exact_action : ∀ post, Action e b post (decode e.input) ↔
    (run e st).success ∧ State e.hash u ((run e st).after st) post
  rollback : ¬(run e st).success → (run e st).after st = st
  untouched : ∀ p, (∀ w ∈ (result e b).changes, p ≠ key e.hash w.1) →
    (run e st).after st p = st p

theorem verify_call (nd : u.Nodup) (sep : Separated e.hash u) (a : State e.hash u st b)
    (cov : Covers u e.caller (decode e.input)) (fit : Fits (decode e.input)) :
    Verified u e st b := by
  have code : run e st = realize e.hash st (result e b) :=
    (direct e st).trans (exact_call sep a.rep a.valid cov)
  have next : State e.hash u ((run e st).after st) ((result e b).next b) := by
    rw [code,after_eq]
    exact ⟨next_well nd a.valid cov fit,rep_commit sep a.rep (local_spec b cov)⟩
  refine ⟨code,?_,next,?_,?_,?_⟩
  · rw [code]; cases result e b <;> simp [realize]
  · intro post
    have eq : (run e st).success ↔ (result e b).success := by rw [code,success_eq]
    rw [← action_iff a.valid,eq]
    exact and_congr_right fun _ => ⟨fun hp => hp ▸ next,fun g => unique_book next g⟩
  · cases run e st <;> simp [Out.success,Out.after]
  · intro p hn
    rw [code,after_eq]; exact frame _ _ _ _ hn

structure Frame where
  caller : Nat
  value : Nat
  data : List UInt8
  static : Bool

def Frame.env (h : Hash) (self : Nat) (f : Frame) : Env :=
  ⟨h,self,f.caller,Dispatch.calldata f.data f.value,f.static⟩

def Frame.covered (u : List Nat) (f : Frame) :=
  Covers u f.caller (decode (Dispatch.calldata f.data f.value))

theorem single (nd : u.Nodup) (sep : Separated h u) (a : State h u st b)
    (self : Nat) (f : Frame) (cov : f.covered u) :
    Verified u (f.env h self) st b :=
  verify_call nd sep a cov (decode_fits f.data f.value)

-- Execute the next frame on the store actually left by its predecessor.
-- Rejected frames are included in the trace.
def Trace (h : Hash) (self : Nat) (u : List Nat) : Store → Book → List Frame → Prop
  | s, a, [] => State h u s a
  | s, a, f::fs =>
    let env := f.env h self
    Verified u env s a ∧ Trace h self u ((run env s).after s) ((result env a).next a) fs

theorem trace (nd : u.Nodup) (sep : Separated h u) (a : State h u st b)
    (self : Nat) (fs : List Frame) (cov : ∀ f ∈ fs, f.covered u) :
    Trace h self u st b fs := by
  induction fs generalizing st b with
  | nil => exact a
  | cons f fs ih =>
    have one := single nd sep a self f (cov f (by simp))
    exact ⟨one, ih one.next_state (fun v hv => cov v (by simp [hv]))⟩

theorem complete (nd : u.Nodup) (sep : Separated h u) (hs : sender ∈ u) (nz : sender ≠ 0)
    (self value : Nat) (fs : List Frame) (cov : ∀ f ∈ fs, f.covered u) :
    deploy h self sender value =
      .ok runtime (event self transferTopic 0 sender ERC20.supply) (initial h sender) ∧
    Trace h self u (initial h sender) (minted sender) fs := by
  have base := constructor_ok nd sep hs nz self value
  exact ⟨base.1,trace nd sep base.2 self fs cov⟩

#print axioms artifact
#print axioms entry_clean
#print axioms linked
#print axioms copied
#print axioms deploy_zero
#print axioms constructor_ok
#print axioms reject
#print axioms action_iff
#print axioms single
#print axioms complete
end Fixed
