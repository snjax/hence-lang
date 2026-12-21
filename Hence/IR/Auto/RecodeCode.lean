import Hence.IR.Auto.Recode
import Hence.IR.Auto.Power
import Hence.IR.Auto.Instruction

namespace Hence.IR.Auto
open EVM

namespace Migration

/-- Read all source words first. Each target word is computed from the entry
    snapshot even for cycles or overlapping layouts. Logs are unchanged. -/
def Applied (p : Plan) (l : Layout) (s t : Storage.State) : Prop :=
  t.current = (apply p l s).current ∧ t.logs = s.logs

/-- Use one step per SLOAD. Normalizing a chain of touches definitionally
    may repeatedly expand the entire warmed state. -/
theorem Applied.touch {l : Layout} {s t : Storage.State} {k : Nat} (a : Applied [] l s t) :
    Applied [] l s (t.touch k) := a

theorem Applied.store {p : Plan} {l : Layout} {s t : Storage.State} {k v f} {e : Storage.Env}
    (a : Applied p l s t) (eq : v = Encoding.eval (state l s) f) :
    Applied ((k,f)::p) l s (t.store e k v) := by
  refine ⟨?_,a.2⟩
  funext x
  by_cases h : x = k
  · subst x; simp [apply,List.lookup,eq]
  · rw [Storage.State.store_other _ _ h,a.1]
    simp [apply,List.lookup,show (x == k) = false by simp [h]]

/-- An unguarded local runtime. Static frames fault. Other frames either
    exhaust their gas and roll back or finish with exactly the planned writes.
    This proof only needs the encoding bounds, independently of the DSL. -/
def Executes (p : Plan) (l : Layout) (code : Bytes) (cap : Nat) : Prop :=
  ∀ s : Storage.State, s.Valid → (∀ w ∈ p, Encoding.Safe (state l s) w.2) →
  ∀ (i : Input) (e : Storage.Env),
    if e.static then ∀ gas, Storage.run code i e gas s = (.exception,s)
    else ∃ t, Finished code i e s cap false [] t ∧ Applied p l s t

variable {p : Plan} {d d' : DSL.Contract} {l l' : Layout} {s t : Storage.State}
  {code : Bytes} {cap : Nat}

theorem Applied.admissible (a : Applied p l s t) (m : Migrates p d l d' l')
    (stable : Durable l') (ready : Ready d l s) :
    Ready d' l' t ∧ RetainedAcross d l d' l' s t := by
  obtain ⟨_,ok,kept⟩ := m.2.2 s ready
  refine ⟨ok.reset stable a.1.symm,?_⟩
  unfold RetainedAcross
  rw [stable.same a.1]
  exact kept

open World.Execution

/-- The surrounding protocol must enter this frame exactly once, under
    authorization. Storage belongs to the frame owner, even when the code
    provider is a different address. The frame does not select an
    implementation. -/
theorem Executes.world {j : World.Execution.State} {f : World.Frame}
    (exec : Executes p l code cap) (m : Migrates p d l d' l')
    (stable : Durable l') (h : WorldReady d l code j f) (free : Vacant l (project j f.owner)) :
    if f.readOnly then ∀ gas, run j {f with gas} = some ⟨j,.exception,0,[]⟩
    else ∃ t, Gate.Tariff j f cap false [] t ∧ Applied p l (project j f.owner) t ∧
      Ready d' l' t ∧ RetainedAcross d l d' l' (project j f.owner) t := by
  have ready : Ready d l (project j f.owner) := ⟨h.good,free⟩
  have out := exec _ h.good.1 (m.2.2 _ ready).1 (World.Pure.input f) (World.Execution.context j f)
  have ro : (World.Execution.context j f).static = f.readOnly := rfl
  rw [ro] at out
  split <;> rename_i branch
  · rw [ite_eq_left branch] at out
    exact fun gas => localException (f := {f with gas}) h.ordinary h.installed (out gas)
  · rw [ite_eq_right branch] at out
    obtain ⟨t,path,equal⟩ := out
    exact ⟨t,h.tariff path,equal,equal.admissible m stable ready⟩

end Migration

/-- The independent request binds the exact runtime bytes as well as the
    pre-existing plan, both layouts, both programs and retention policies. -/
def ExecutableMigration (code : Bytes) (cap : Nat) (fromLayout toLayout : Layout)
    (p : Migration.Plan) (abi behavior first second : Bool)
    (a : List Nat) (ca ra : Bytes) (b : List Nat) (cb rb : Bytes) : Prop :=
  Migration.Executes p fromLayout code cap ∧
  MigratedVersion fromLayout toLayout p abi behavior first second a ca ra b cb rb

/-- A successful old deployment and any history may precede the migration.
    In the non-static frame, every budget at or above the certified threshold
    admits the new implementation on the actual EVM state. No replacement
    constructor runs. Choosing the code and authorizing the switch are external. -/
theorem ExecutableMigration.transactions {code cap l l' p abi behavior first second raw init rt raw' init' rt'}
    {sender addr value gas access c paid data s t}
    (v : ExecutableMigration code cap l l' p abi behavior first second raw init rt raw' init' rt')
    (caller : sender < 2^160) (suffix : first = false → data = [])
    (created : Deployment.run (init ++ data) sender addr value gas access = .created c s paid)
    (prior : Transactions c s t) (i : Input) (e : Storage.Env) (rw : e.static = false) :
    ∃ a b u, Version raw a l init rt first ∧ Version raw' b l' init' rt' second ∧
      Finished code i e t cap false [] u ∧ Migration.Applied p l t u ∧
      RetainedAcross a l b l' t u ∧ ∀ z, Transactions rt' u z → Ready b l' z := by
  obtain ⟨exec,a,b,left,right,old,new,m,_⟩ := v
  obtain ⟨rfl,start⟩ := left.fresh caller suffix created
  have ready := left.runtime.transactions old.stable start prior
  have out := exec _ ready.1.1 (m.2.2 t ready).1 i e
  rw [rw,ite_eq_right (by decide)] at out
  obtain ⟨u,path,same⟩ := out
  obtain ⟨ok,kept⟩ := same.admissible m new.stable ready
  exact ⟨a,b,u,left,right,path,same,kept,fun _ => right.runtime.transactions new.stable ok⟩

end Hence.IR.Auto
