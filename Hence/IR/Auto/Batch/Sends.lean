import Hence.DSL.Fixed.Sends
import Hence.IR.Auto.Batch.Property
import Hence.IR.Auto.Remote.Total

/-! Project a checked sequence receipt to the ordered direct child frames.
Every receipt on this path belongs to the same execution, including changes
made by its descendants. A true reply is only an ABI assertion. -/
namespace Hence.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage FrameProof
set_option maxHeartbeats 1200000

namespace Calls
open Remote.Sequence

inductive Path (f : World.Frame) (last : State) : State → List Observation → Transcript → Prop where
  | done {obs} : Path f last last obs []
  | refused {j obs req p target kind tail}
      (site : Sent j f obs req p target kind) (full : j.depth+1 > 1024)
      (sub : Path f last j obs tail) : Path f last j obs ((req,.reverted) :: tail)
  | answered {j obs req p target kind a tail}
      (site : Sent j f obs req p target kind) (fits : j.depth+1 ≤ 1024)
      (child : Remote.Child j.ledger.code f.owner req (kind.entry p target) (kind.child p target req))
      (actual : World.Execution.run (kind.entry p target) (kind.child p target req) = some a)
      (sub : Path f last (kind.after j f a) (obs ++ kind.visits p target req a) tail) :
      Path f last j obs ((req,kind.reply a.exit) :: tail)

theorem transcript {σ : Type} {f : World.Frame} {last j : State} {r : Result σ}
    {obs : List Observation} {prog : DSL.Fixed.Flow (Result σ)}
    (ok : Completed f last r j obs prog) :
    ∃ tr, Path f last j obs tr ∧ prog.replay tr = some (.success r) := by
  induction ok with
  | here => exact ⟨[],.done,rfl⟩
  | deep site full _ ih =>
    obtain ⟨tr,path,ok⟩ := ih
    exact ⟨_,.refused site full path,by simp [DSL.Fixed.Flow.replay,ok]⟩
  | answered site fits actual _ ih =>
    obtain ⟨tr,path,ok⟩ := ih
    exact ⟨_,.answered site fits (site.child fits) actual path,by simp [DSL.Fixed.Flow.replay,ok]⟩

/-- A certificate must select a sequence group for this method. No claim
about sends is vacuously proved by testing the wrong entry mode. -/
def covered {σ : Type} (ds : List (Endpoint σ)) (gs : List (Group σ)) (name : String) :=
  gs.all fun g => match g.mode with
    | .sequence _ => true
    | _ => (pick ds g.indices).all fun e => !(e.header.name == name)

theorem selected {σ : Type} {ds : List (Endpoint σ)} {gs : List (Group σ)}
    {name : String} {d : Endpoint σ} {g : Group σ}
    (all : covered ds gs name = true) (mem : g ∈ gs)
    (row : d ∈ pick ds g.indices) (method : d.header.name = name) :
    ∃ inv, g.mode = .sequence inv := by
  have h := List.all_eq_true.mp all g mem
  generalize g.mode = m at h ⊢
  cases m with
  | sequence inv => exact ⟨inv,rfl⟩
  | _ => simpa [method] using List.all_eq_true.mp h d row

theorem sameEncoding {σ : Type} {encode : σ → List Nat} {a b : σ} {s t : Storage.State}
    (width : ∀ x y, (encode x).length = (encode y).length)
    (change : Applied encode s a t)
    (post : t.current = overlay (encode b) s.current) : encode a = encode b := by
  apply List.ext_getElem (width _ _)
  intro i left right
  have eq := congrFun (change.symm.trans post) i
  simpa only [overlay, List.getElem?_eq_getElem left, List.getElem?_eq_getElem right,
    Option.getD_some] using eq

theorem same {σ : Type} {encode : σ → List Nat} {a b : σ} {s t : Storage.State}
    (inj : ∀ x y, encode x = encode y → x = y) (width : ∀ x y, (encode x).length = (encode y).length)
    (change : Applied encode s a t)
    (post : t.current = overlay (encode b) s.current) : a = b :=
  inj a b (sameEncoding width change post)

end Calls

variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode : σ → List Nat} {inv P : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {name : String} {spec : Sends.Spec σ}

def Outgoing (rt : Bytes) (router : Bucket.Plan) (ds : List (Endpoint σ)) (groups : List (Group σ))
    (encode : σ → List Nat) (ready : σ → Storage.State → Prop)
    (name : String) (spec : Sends.Spec σ) : Prop :=
  ∀ ⦃j : State⦄ ⦃a⦄ ⦃f : World.Frame⦄ ⦃o b⦄, j.ledger.code f.codeAt = rt →
    f.codeAt = f.owner → ready a (project j f.owner) → StrictStep router ds groups encode j a f o b →
    ∀ d ∈ ds, d.header.name = name → Hit f d → o.exit.success = true →
      let expected := spec a (Surface.message j f) (Surface.params d.header (World.Pure.input f)) b
      expected.defined ∧ ∃ anchor t, Calls.Path f anchor j [] (expected.calls.map Sends.ack) ∧
        o.pending.ledger = (patch anchor f.owner t).ledger

/-- A receipt fixes the encoded post-state. A claim may inspect it only
through properties preserved by equality of those words. -/
theorem Certified.outgoingCongr
    (certified : Certified init rt plan ctor encode inv router events ds groups ready)
    (methods : Sends.Claim P ds name spec) (pre : ∀ a s, ready a s → P a)
    (covered : Calls.covered ds groups name = true)
    (respects : ∀ a c xs x y, encode x = encode y → spec a c xs x = spec a c xs y) :
    Outgoing rt router ds groups encode ready name spec := by
  intro j a f o b image direct start step d mem method hit success
  have actual := step.actual
  have native : World.Calls.precompile f.codeAt = false := by
    cases h : World.Calls.precompile f.codeAt
    · rfl
    · simp [World.Execution.run,h] at actual
  cases step.step with
  | abort failed _ => simp [failed] at success
  | @commit e member tag free allow _ _ _ _ change _ =>
    have eq := certified.runtime.unique member mem (tag.symm.trans hit)
    subst e
    obtain ⟨g,group,row,checked⟩ := certified.runtime.checked certified.supplied image native
      direct start free mem hit allow
    obtain ⟨_,mode⟩ := Calls.selected covered group row method
    rw [mode,Checked] at checked
    have proof := checked.receipt f.gas
    change Remote.Sequence.Handles _ _ _ _ _ _ (World.Execution.run j f) at proof
    rw [actual] at proof
    obtain ⟨anchor,r,t,done,_,_,patching,_,_,post⟩ :=
      proof.result success (Classical.byContradiction free)
    obtain ⟨tr,path,replay⟩ := Calls.transcript done
    obtain ⟨calls,trace,defined,sends⟩ := methods.atMethod mem method a (Surface.message j f)
      (Surface.params d.header (World.Pure.input f)) (pre _ _ start) (canonical j f) replay
    have same := Calls.sameEncoding (b := r.state) certified.width change (by
      change o.pending.ledger.state.current f.owner = _
      rw [patching]
      simpa only [patch,ite_true] using post.2.2.2)
    rw [← respects _ _ _ _ _ same] at defined sends
    rw [trace,sends] at path
    exact ⟨defined,anchor,t,path,patching⟩

theorem Certified.outgoing
    (certified : Certified init rt plan ctor encode inv router events ds groups ready)
    (methods : Sends.Claim P ds name spec) (pre : ∀ a s, ready a s → P a)
    (covered : Calls.covered ds groups name = true) (inj : ∀ x y, encode x = encode y → x = y) :
    Outgoing rt router ds groups encode ready name spec :=
  certified.outgoingCongr methods pre covered fun a c xs x y h =>
    congrArg (spec a c xs) (inj x y h)

end Hence.IR.Auto.Batch.Timed
