import Hence.IR.Auto.MigrationRelay
import Hence.IR.Auto.RecodeCode

/-! A proxy with two fixed code addresses and one monotone version bit.
    The migration runs in the proxy frame. The body has no CALL, and
    the switch commits only after all stores. -/
namespace Hence.Proof.Account.Proxy.Recode
open EVM IR IR.Auto
set_option maxHeartbeats 500000
set_option maxRecDepth 6000

def loadVersion (c : Bytes) (pc : Nat) :=
  Region.sees c pc [.op 0x5f,.op 0x19,.op 0x54,.lit 1 (pc+10),.op 0x56]

def testVersion (c : Bytes) (pc fail : Nat) :=
  Region.sees c (pc+10) [.op 0x5b,.lit 1 fail,.op 0x57]

/-- One-time version check at a relocated branch. The jump skips any
    typed-error return block, whose instructions are checked separately. -/
theorem version {c : Bytes} {pc fail admin : Nat} {i : Input} {e : Storage.Env} {s : Storage.State}
    (reject : Region.reject c fail = true)
    (load : loadVersion c pc = true)
    (dest : pc+10 ∈ jumpdests c)
    (test : testVersion c pc fail = true)
    (h : Storage.Plain c i e {} s 60
      ⟨if admin = e.caller ∧ i.value = 0 then pc else fail,[],[]⟩ s) :
    if admin = e.caller ∧ i.value = 0 ∧ s.current tag = 0 then
      Reached c i e s 2190 ⟨pc+14,[],[]⟩ (s.touch tag)
    else Finished c i e s 2195 true [] s := by
  simp only [loadVersion,testVersion,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at load test
  obtain ⟨z,n,read,⟨p,addr⟩,jump,_⟩ := load
  obtain ⟨label,⟨push,deny⟩,branch,_⟩ := test
  by_cases auth : admin = e.caller ∧ i.value = 0
  · rw [ite_eq_left auth] at h
    have a := Reached.start h (Nat.le_refl _)
    have b := instruction a _ [0] (Region.op5f z) (by simp)
    have key := instruction b _ [tag] (Region.op19 n) (by simp)
    have loaded := key.load read (by simp)
    have q := instruction loaded _ _ (Storage.step_next (Steps.push1 p addr)) (by simp)
    have j := instruction q _ _ (Storage.jump jump dest) (by simp)
    have f := instruction j _ _ (Region.op5b label) (by simp)
    have g := instruction f _ _ (Storage.step_next (Steps.push1 push deny)) (by simp)
    have k := instruction g _ _ (Storage.branchWord branch (rejectDestination reject)) (by simp)
    by_cases empty : s.current tag = 0
    · rw [ite_eq_left empty] at k
      rw [ite_eq_left ⟨auth.1,auth.2,empty⟩]
      exact k
    · rw [ite_eq_right empty] at k
      rw [ite_eq_right (fun h => empty h.2.2)]
      exact k.abort reject (by decide) (by decide)
  · rw [ite_eq_right auth] at h
    rw [ite_eq_right (fun h => auth ⟨h.1,h.2.1⟩)]
    exact (Reached.start h (Nat.le_refl _)).abort reject (by decide) (by decide)

theorem allowed (d : Image) (i : Input) (e : Storage.Env) (s : Storage.State)
    (hit : read 4 i.data = Proxy.selector) :
    if d.admin.val = e.caller ∧ i.value = 0 ∧ s.current tag = 0 then
      Reached d.runtime i e s 2190 ⟨127,[],[]⟩ (s.touch tag)
    else Finished d.runtime i e s 2195 true [] s := by
  have reject : Region.reject d.runtime 79 = true := by
    apply Region.rejectAppend d.body
    · exact (show 83 ≤ 127 from by decide)
    · simp only [Region.reject,Region.sees,d.jumps]
      rcases d with ⟨⟨_,_,_,w⟩,_⟩
      cases w <;> rfl
  apply version (pc := 113) (fail := 79) reject _ _ _ (authorize d i e s hit)
  · rfl
  · apply Region.destAppend
    rw [d.jumps]
    split <;> decide
  · rfl

end Hence.Proof.Account.Proxy.Recode

namespace Hence.IR.Auto
open EVM World.Execution
open Proof.Account.Proxy (tag)
open Proof.Account.Proxy.Recode (Image)

namespace Migration

/-- The reserved slot must neither overlap writable data nor affect the
    decoded state, including derived expressions with no writable slot. -/
structure Isolated (d : DSL.Contract) (l : Layout) : Prop where
  outside : ¬ Allocated l tag
  independent : ∀ (s : Storage.State) e, state l (s.store e tag 1) = state l s
  selectors : ∀ m ∈ d.methods, methodID m.toSignature.canonical ≠ Proof.Account.Proxy.selector
  errors : ∀ x ∈ d.errors, x.inputs.length ≤ 3

/-- Each post-migration state owns exactly one extra nonzero word. -/
def Active (d : DSL.Contract) (l : Layout) (s : Storage.State) : Prop :=
  Good d l s ∧ s.current tag = 1 ∧ ∀ k, k ≠ tag → ¬ Allocated l k → s.current k = 0

def ActivatesAt (p : Plan) (l : Layout) (d : Proof.Account.Proxy.Config) (code : Bytes) (cap : Nat) : Prop :=
  ∀ s : Storage.State, s.Valid → (∀ w ∈ p, Encoding.Safe (state l s) w.2) →
  ∀ (i : Input) (e : Storage.Env), read 4 i.data = Proof.Account.Proxy.selector →
    d.admin.val = e.caller ∧ i.value = 0 ∧ s.current tag = 0 →
    if e.static then ∀ gas, Storage.run code i e gas s = (.exception,s)
    else ∃ t, Finished code i e s cap false [] (t.store e tag 1) ∧ Applied p l s t

def Activates (p : Plan) (l : Layout) (d : Image) (cap : Nat) : Prop :=
  ActivatesAt p l d d.runtime cap

variable {p : Plan} {a b : DSL.Contract} {l l' : Layout} {d : Image} {cap : Nat}
  {j : State} {f : World.Frame} {s t : Storage.State}

theorem Applied.active (moved : Applied p l s t) (m : Migrates p a l b l')
    (stable : Durable l') (reserve : Isolated b l') (ready : Ready a l s) (e : Storage.Env) :
    Active b l' (t.store e tag 1) ∧ RetainedAcross a l b l' s (t.store e tag 1) := by
  obtain ⟨⟨⟨valid,inv⟩,free⟩,kept⟩ := moved.admissible m stable ready
  refine ⟨⟨⟨valid.store _ _ (by decide),?_⟩,Storage.State.store_at ..,?_⟩,?_⟩
  · rw [reserve.independent]; exact inv
  · intro k ne outside
    rw [Storage.State.store_other _ _ ne]
    exact free k outside
  · unfold RetainedAcross
    rw [reserve.independent]
    exact kept

/-- This applies even if the active implementation has changed all
    application storage since the first upgrade. No old invariant is used. -/
theorem denied (h : WorldReady a l d.runtime j f)
    (hit : read 4 f.data = Proof.Account.Proxy.selector)
    (reject : ¬ (d.admin = f.sender ∧ f.value = 0 ∧ j.ledger.state.current f.owner tag = 0)) :
    Gate.Tariff j f 2195 true [] (project j f.owner) := by
  have step := Proof.Account.Proxy.Recode.allowed d (World.Pure.input f)
    (World.Execution.context j f) (project j f.owner) hit
  rw [ite_eq_right (fun x => reject ⟨Fin.ext x.1,x.2⟩)] at step
  exact h.tariff step

/-- The exact threshold includes the last store and its stipend check.
    Lower budgets revert all writes to the entry snapshot. -/
theorem ActivatesAt.world {d : Proof.Account.Proxy.Config} {code : Bytes}
    (exec : ActivatesAt p l d code cap) (m : Migrates p a l b l')
    (stable : Durable l') (reserve : Isolated b l') (h : WorldReady a l code j f)
    (free : Vacant l (project j f.owner)) (hit : read 4 f.data = Proof.Account.Proxy.selector)
    (auth : d.admin = f.sender ∧ f.value = 0 ∧ j.ledger.state.current f.owner tag = 0) :
    if f.readOnly then ∀ gas, run j {f with gas} = some ⟨j,.exception,0,[]⟩
    else ∃ u, Gate.Tariff j f cap false [] u ∧
      Active b l' u ∧ RetainedAcross a l b l' (project j f.owner) u ∧
      u.logs = j.ledger.state.logs := by
  have ready : Ready a l (project j f.owner) := ⟨h.good,free⟩
  have out := exec _ h.good.1 (m.2.2 _ ready).1 (World.Pure.input f)
    (World.Execution.context j f) hit ⟨congrArg Fin.val auth.1,auth.2⟩
  rw [show (World.Execution.context j f).static = f.readOnly from rfl] at out
  split <;> rename_i branch
  · rw [ite_eq_left branch] at out
    exact fun gas => localException (f := {f with gas}) h.ordinary h.installed (out gas)
  · rw [ite_eq_right branch] at out
    obtain ⟨t,path,moved⟩ := out
    obtain ⟨post,kept⟩ := moved.active m stable reserve ready (World.Execution.context j f)
    exact ⟨_,h.tariff path,post,kept,moved.2⟩

theorem Activates.world (exec : Activates p l d cap) (m : Migrates p a l b l')
    (stable : Durable l') (reserve : Isolated b l') (h : WorldReady a l d.runtime j f)
    (free : Vacant l (project j f.owner)) (hit : read 4 f.data = Proof.Account.Proxy.selector)
    (auth : d.admin = f.sender ∧ f.value = 0 ∧ j.ledger.state.current f.owner tag = 0) :
    if f.readOnly then ∀ gas, run j {f with gas} = some ⟨j,.exception,0,[]⟩
    else ∃ u, Gate.Tariff j f cap false [] u ∧
      Active b l' u ∧ RetainedAcross a l b l' (project j f.owner) u ∧
      u.logs = j.ledger.state.logs :=
  ActivatesAt.world (d := d.toConfig) exec m stable reserve h free hit auth

/-- A finite proof over all names plus a disjoint bank proof covers even
    unspecified keys. A derived field may depend on many source words. -/
theorem independent (names : Declared a l) (outside : ¬ Allocated l tag)
    (scalars : ∀ (s : Storage.State) e, ∀ x ∈ a.scalars ++ a.addresses,
      state l (s.store e tag 1) (.scalar x) = state l s (.scalar x)) :
    ∀ (s : Storage.State) e, state l (s.store e tag 1) = state l s := by
  intro s e
  apply Migration.equal names names (fun _ h => h) (fun _ h => h)
  constructor
  · intro x hx
    rw [ite_eq_left hx]
    exact scalars s e x hx
  · intro x hx owner
    rw [ite_eq_left hx]
    simp only [state]
    split
    next base found =>
      split
      next bound =>
        apply Storage.State.store_other
        intro eq
        obtain ⟨u,v,h,_⟩ := List.lookup_eq_some_iff.mp found
        apply outside
        refine .inr ⟨(x,base),by rw [h]; simp,?_⟩
        change base ≤ tag ∧ tag < base + 2^160
        omega
      next => rfl
    next => rfl

end Migration

/-- An independently requested proxy runtime, the pinned three addresses,
    and a single source/ABI/storage witness for both execution paths. -/
def ProxyMigration (code : Bytes) (admin firstAddr secondAddr : World.Address) (cap : Nat)
    (l l' : Layout) (p : Migration.Plan) (abi behavior first second : Bool)
    (raw : List Nat) (init rt : Bytes) (raw' : List Nat) (init' rt' : Bytes) : Prop :=
  ∃ (d : Image) (a b : DSL.Contract),
    d.runtime = code ∧ d.toConfig = ⟨admin,firstAddr,secondAddr,true⟩ ∧
    (10 < admin.val ∧ 10 < firstAddr.val ∧ 10 < secondAddr.val ∧
      admin ≠ firstAddr ∧ admin ≠ secondAddr ∧ firstAddr ≠ secondAddr ∧ code.length ≤ 24576) ∧
    Migration.Activates p l d cap ∧ Migration.Isolated a l ∧ Migration.Isolated b l' ∧
    Version raw a l init rt first ∧ Version raw' b l' init' rt' second ∧
    StorageMap a l ∧ StorageMap b l' ∧ Migrates p a l b l' ∧
    (abi = true → Retention.KeepsABI ⟨a,[]⟩ ⟨b,[]⟩) ∧
    (behavior = true → Retention.KeepsBehavior a b)

end Hence.IR.Auto
