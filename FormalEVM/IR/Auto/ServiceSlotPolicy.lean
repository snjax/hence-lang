import FormalEVM.IR.Auto.ServiceDispatchPolicy
import FormalEVM.IR.Auto.ServiceRoots

/-! A permit selects a subset of successful service calls whose certified
    postcondition guarantees unchanged persistent slots. The slot invariant
    is propagated from the opening world through all root calls, including
    failures and discarded results. Child input obligations concern only
    actual entries in the execution tree. -/
namespace FormalEVM.IR.Auto.ServiceReplay.ServiceRoots
open World World.Execution Proof
attribute [local irreducible] run

structure SlotPolicy (image : Bytes) (allowed : Domain) (ready : EVM.Storage.State → Prop)
    (permits : Frame → Bool) : Prop where
  same : ∀ {a b}, ready a → b.current = a.current → ready b
  post : ∀ {j f o}, Installed image j f → allowed j f → ready (project j f.owner) →
    run j f = some o → o.exit.success = true →
    ready (project o.pending f.owner) ∧
      (permits f = true → (project o.pending f.owner).current = (project j f.owner).current)

def ChildInputs (owner : Address) (allowed : Domain) (permits : Frame → Bool)
    (qs : List RecordedCall) : Prop :=
  ∀ q ∈ qs, q.frame.owner ≠ owner → q.keep = true → q.receipt.exit.success = true →
    ∀ {j : State} {f : Frame}, f.owner = owner → f.codeAt = f.owner →
      f.readOnly = false → permits f = true →
      (∃ o ∈ q.receipt.observed, o.frame = f ∧ o.exit.success = true) →
      Coverage.Descendant q.entry q.frame j f →
      j.ledger.state.current owner = q.entry.ledger.state.current owner → allowed j f

namespace SlotPolicy
variable {raw deps p} {body : Bytes} {allowed : Domain} {permits : Frame → Bool}
  {ds : List Bundle.Item} {d : Bundle.Item} {j k : State} {qs : List RecordedCall}
  {inputs : List Request} {ready : EVM.Storage.State → Prop}

/-- Invert an executable selector filter using the image's existing dispatch
    certificate, including its uniqueness proof. The fallback only permits an
    exact empty message when requested, never a short or unknown selector. -/
def abi {ρ : Type} (rows : List ρ) (describe : ρ → DSL.Service.Endpoint)
    (select : ρ → Bool) (receiver : Bool) (f : Frame) :=
  if f.data.isEmpty then receiver else Protection.dispatch rows describe select false f

theorem abi_named {ρ : Type} {rows : List ρ} {describe : ρ → DSL.Service.Endpoint}
    (select : ρ → Bool) (receiver : Bool) {plan targets recv} {r : ρ} {f : Frame} {xs}
    (checked : Dispatch raw deps body plan targets recv rows describe)
    (src : DSL.Service.Translation raw deps p) (mem : r ∈ rows)
    (route : ServiceRoute.route p (Pure.input f) = (.named (describe r).name,xs))
    (hit : Region.sig (Pure.input f) = ServiceRoute.tag (describe r)) :
    abi rows describe select receiver f = select r := by
  rcases (checked src).2 (Pure.input f) with invalid | ⟨_,empty,_⟩ | ⟨s,_,_,_,long,_,_,unique,_⟩
  · simp [route] at invalid
  · simp [route] at empty
  · cases unique r mem hit
    change 4 ≤ f.data.length at long
    have nonempty : f.data.isEmpty = false := by
      cases h : f.data <;> simp [h] at long ⊢
    rw [abi,nonempty]
    exact Protection.matched select false long mem hit unique

/-- The same success proof used for DSL conformance establishes the slot
    policy. Selector membership alone cannot establish the postcondition. -/
theorem of_success {α : Type} {rep : EVM.Storage.State → α → Prop} {step : Relation α}
    (safe : Safety raw deps body) (src : DSL.Service.Translation raw deps p)
    (rule : SuccessRule body p allowed rep step)
    (same : ∀ {a b : EVM.Storage.State} {s}, rep a s → b.current = a.current → rep b s)
    (posts : ∀ {j f s o t}, step j f s o t → permits f = true →
      (project o.pending f.owner).current = (project j f.owner).current) :
    SlotPolicy body allowed (fun st => ∃ s, rep st s) permits := by
  refine ⟨fun ⟨s,r⟩ eq => ⟨s,same r eq⟩,?_⟩
  rintro j f o img fit ⟨s,st⟩ ran ok
  obtain ⟨t,⟨_,transition⟩,next,_⟩ := safe.transition src rule img fit st ran
  rcases transition with ⟨fail,_⟩ | ⟨_,_,_,effect⟩
  · simp [ok] at fail
  exact ⟨⟨t,next⟩,posts effect⟩

/-- Apply the semantic rule at entries reached from foreign roots. -/
theorem preserves (policy : SlotPolicy d.image allowed ready permits)
    (member : d ∈ ds) (atEntry : ∀ q ∈ qs, ready (project q.entry d.target))
    (children : ChildInputs d.target allowed permits qs) :
    Preserves ds d.target permits qs := by
  apply Preserves.of_rule member
  intro q mem other keep ok u f o here img rw pass good seen visit slots ran
  obtain ⟨obs,inList,eq,exit⟩ := seen
  have fit := children q mem other keep ok here img.direct rw pass
    ⟨obs,inList,eq,by rw [exit,good]⟩ visit slots
  have before : ready (project u f.owner) :=
    policy.same (atEntry q mem) (by rw [here]; exact slots)
  have same := (policy.post img fit before ran good).2 pass
  rw [here] at same
  exact same

/-- Only the initial representation must be supplied. The proof reuses
    earlier checked root transitions to reconstruct child preconditions. -/
theorem stable {items : List Bundle.Item} {check : Domain} {α}
    {index : Address → α} {domain : α → Domain}
    (policy : SlotPolicy d.image (domain (index d.target)) ready permits)
    (member : d ∈ ds) (seen : ServiceNetwork.Observed ds qs k)
    (played : driveJournal j inputs = some (qs,k))
    (initial : ready (project j d.target))
    (fit : Admits items (fun u f => domain (index f.owner) u f) check j inputs)
    (children : ChildInputs d.target (domain (index d.target)) permits qs)
    (pass : safeVisits d.target permits qs = true) : Stable d.target qs := by
  induction inputs generalizing j qs with
  | nil =>
    simp only [driveJournal, Option.some.injEq, Prod.mk.injEq] at played
    obtain ⟨rfl,rfl⟩ := played
    simp [Stable]
  | cons i rest ih =>
    obtain ⟨funds,_,direct,dom,_,laterFit⟩ := fit
    simp only [driveJournal,funds,not_true_eq_false,ite_false,bind,Option.bind,pure,Pure.pure] at played
    split at played
    · contradiction
    next o ran =>
      dsimp only at played
      split at played
      · contradiction
      next result tail =>
        obtain ⟨more,final⟩ := result
        cases played
        let q := i.record j o
        have before : ready (project q.entry d.target) := policy.same initial
          (by unfold project; exact congrFun (i.slots j) d.target)
        rw [safeVisits,List.all_cons,Bool.and_eq_true] at pass
        have one : Stable d.target [q] := by
          have sub : [q] ⊆ q :: more := by simp
          exact safe_stable (ds := ds) (k := final)
            ⟨seen.1,fun r h => seen.2 r (sub h)⟩ (by simpa [safeVisits] using pass.1)
            (policy.preserves member (by simpa using before) (fun r h => children r (sub h)))
        have nextReady : ready (project (i.settle j o) d.target) := by
          unfold Request.settle Attempt.finish
          split
          · next keep =>
            split
            · next good =>
              by_cases own : i.frame.owner = d.target
              · rw [own] at dom
                have img : Installed d.image (i.credit j) i.frame := by
                  refine ⟨direct,?_,?_⟩
                  · rw [show i.frame.codeAt = d.target from direct.trans own]
                    exact (seen.2 q (.head _)).1.1 d member
                  · unfold run at ran
                    split at ran <;> first | contradiction | exact Bool.eq_false_iff.mpr (by assumption)
                rw [←own]
                exact (policy.post img dom (by rw [own]; exact before) ran good).1
              · exact policy.same before (one q (.head _) own keep good)
            · exact policy.same initial (congrFun (i.opened j).2 _)
          · exact policy.same initial (congrFun (i.opened j).2 _)
        have later := ih ⟨seen.1,fun r h => seen.2 r (.tail _ h)⟩ tail nextReady
          (laterFit o ran) (fun r h => children r (.tail _ h)) pass.2
        intro r mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact one q (.head _)
        exact later r rest

end SlotPolicy
end FormalEVM.IR.Auto.ServiceReplay.ServiceRoots
