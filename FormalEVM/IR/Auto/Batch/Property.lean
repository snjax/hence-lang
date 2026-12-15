import FormalEVM.IR.Auto.Batch.Total
import FormalEVM.DSL.Fixed.Property

/-! Transport a property of an entire Fixed API to the actual receipts of a
fresh deployment. The comparison starts over at each frame, including frames
in a single transaction. Rollbacks are present in the measured sequence. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution DSL.Fixed Coverage

variable {σ : Type} {addr : World.Address} {j final : State} {f : World.Frame}
    {a b : σ} {o : Outcome} {ds : List (Endpoint σ)} {encode : σ → List Nat}
    {router : Bucket.Plan} {groups : List (Group σ)}
    {init rt : Bytes} {inv P : σ → Prop} {ready : σ → Storage.State → Prop}
    {events : List Event} {measure : σ → Nat} {ord : DSL.Property.Order}
    {calls : List Invocation} {receipts : List Outcome}

/-- Only the successful branch needs an API member. The endpoint proof
quantifies over every external reply, so it also covers the actual replay. -/
theorem Coverage.Step.measured (h : Step ds encode j a f o b)
    (methods : DSL.Fixed.Property.Claim P ds measure ord) (pre : P a) :
    P b ∧ ord.holds (measure a) (measure b) := by
  have refl := DSL.Fixed.Property.reflexive ord (measure a)
  cases h with
  | abort => exact ⟨pre,refl⟩
  | @commit d mem _ _ _ _ _ path _ _ _ =>
    exact (methods (measure a) d mem a (Surface.message j f)
      (Surface.params d.header (World.Pure.input f)) ⟨pre,refl⟩ (canonical j f)).success path

namespace Batch.Timed
variable {plan : Plan} {ctor : Constructor σ}

/-- The order assertion concerns the same states and receipt as StrictStep.
In particular, it does not discard the exception and rejection witnesses. -/
def Measured (router : Bucket.Plan) (ds : List (Endpoint σ)) (groups : List (Group σ))
    (encode : σ → List Nat) (measure : σ → Nat) (ord : DSL.Property.Order)
    (j : State) (a : σ) (f : World.Frame) (o : Outcome) (b : σ) : Prop :=
  StrictStep router ds groups encode j a f o b ∧ ord.holds (measure a) (measure b)

theorem measuredSeries
    (path : Explains (Online addr rt ready) (StrictStep router ds groups encode)
      calls j a receipts final b)
    (methods : DSL.Fixed.Property.Claim P ds measure ord) (pre : P a) :
    Explains (fun w x => Online addr rt ready w x ∧ P x)
      (Measured router ds groups encode measure ord) calls j a receipts final b ∧ P b := by
  induction path with
  | nil base => exact ⟨.nil ⟨base,pre⟩,pre⟩
  | cons base entry exec step _ ih =>
    obtain ⟨post,holds⟩ := step.step.measured methods pre
    obtain ⟨rest,last⟩ := ih post
    exact ⟨.cons ⟨base,pre⟩ ⟨entry,pre⟩ exec ⟨step,holds⟩ rest,last⟩

/-- All finite lists of direct invocations produce real receipts, and each
pair of neighbouring states satisfies the source order. The caller chooses
the attached value, gas, calldata, static flag and transaction boundaries. -/
def Property (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (ready : σ → Storage.State → Prop)
    (P : σ → Prop) (measure : σ → Nat) (ord : DSL.Property.Order) :=
  ∀ {r : Creation.Request} {data code : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation),
    Creation.run (init ++ data) r = .created code s fee →
    World.Calls.precompile r.addr = false →
    (∀ i ∈ calls, Direct r.addr i.frame) →
    ∃ receipts final, series calls (Creation.activate r.addr code s peers op) = some (receipts,final) ∧
      r.value = 0 ∧ data.length = 32*plan.types.length ∧ code = rt ∧
      ∃ a b, invoke ctor r (decode plan.types.length data) = .done a ∧
        Exact (encode a) s ∧ inv a ∧
        Explains (fun w x => Online r.addr rt ready w x ∧ P x)
          (Measured router ds groups encode measure ord) calls
          (Creation.activate r.addr code s peers op) a receipts final b ∧
        Online r.addr rt ready final b ∧ P b ∧ DSL.Fixed.History ds a b ∧
        Exact (encode b) (project final r.addr) ∧ final.ledger.state.transient r.addr 0 = 0

theorem Total.property (total : Total init rt plan ctor encode inv router ds groups ready)
    (methods : DSL.Fixed.Property.Claim P ds measure ord) (initial : ∀ s, inv s → P s) :
    Property init rt plan ctor encode inv router ds groups ready P measure ord := by
  intro r data code s fee peers op calls deployed native direct
  obtain ⟨outs,last,run,zero,len,img,start,stop,source,slots,good,path,post,rest⟩ :=
    total peers op calls deployed native direct
  obtain ⟨steps,result⟩ := measuredSeries path methods (initial _ good)
  exact ⟨outs,last,run,zero,len,img,start,stop,source,slots,good,steps,post,result,rest⟩

/-- Fixed-width encodings let us relate the order to every persistent slot
at each boundary. Unassigned slots remain zero, including across openings. -/
def WithExact (encode : σ → List Nat) (ready : σ → Storage.State → Prop)
    (a : σ) (s : Storage.State) := ready a s ∧ Exact (encode a) s

theorem exactSeries
    (path : Explains (Online addr rt ready) (StrictStep router ds groups encode)
      calls j a receipts final b)
    (width : ∀ x y, (encode x).length = (encode y).length)
    (direct : ∀ i ∈ calls, Direct addr i.frame) (base : Exact (encode a) (project j addr)) :
    Explains (Online addr rt (WithExact encode ready)) (StrictStep router ds groups encode)
      calls j a receipts final b := by
  induction path with
  | nil live => exact .nil ⟨live.1,live.2,base⟩
  | @cons i rest j a o t _ _ _ live entry exec step _ ih =>
    have same : Exact (encode a) (project (i.enter j) addr) := by
      unfold Invocation.enter
      split <;> exact base
    refine .cons ⟨live.1,live.2,base⟩ ⟨entry.1,entry.2,same⟩ exec step
      (ih (fun k hk => direct k (List.mem_cons_of_mem _ hk)) ?_)
    cases step.step with
    | abort _ back => exact back.symm ▸ same
    | commit _ _ _ _ _ _ _ _ change _ =>
      rw [(direct i (by simp)).2] at change
      exact same.after width change

theorem Total.exact (total : Total init rt plan ctor encode inv router ds groups ready)
    (width : ∀ x y, (encode x).length = (encode y).length) :
    Total init rt plan ctor encode inv router ds groups (WithExact encode ready) := by
  intro r data code s fee peers op calls deployed native direct
  obtain ⟨outs,last,run,zero,len,img,start,stop,source,slots,good,path,post,hist,storage,free⟩ :=
    total peers op calls deployed native direct
  refine ⟨outs,last,run,zero,len,img,start,stop,source,slots,good,exactSeries path width direct ?_,
    ⟨post.1,post.2,storage⟩,hist,storage,free⟩
  unfold Exact
  rw [Creation.activated.2]
  exact slots

abbrev ExactProperty (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (ready : σ → Storage.State → Prop)
    (P : σ → Prop) (measure : σ → Nat) (ord : DSL.Property.Order) :=
  Property init rt plan ctor encode inv router ds groups (WithExact encode ready) P measure ord

theorem Certified.property
    (certified : Certified init rt plan ctor encode inv router events ds groups ready)
    (total : Total init rt plan ctor encode inv router ds groups ready)
    (methods : DSL.Fixed.Property.Claim P ds measure ord) (initial : ∀ s, inv s → P s) :
    ExactProperty init rt plan ctor encode inv router ds groups ready P measure ord :=
  Total.property (total.exact certified.width) methods initial

end Batch.Timed
end FormalEVM.IR.Auto
