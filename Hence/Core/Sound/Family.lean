import Hence.Core.Sound.Open
import Hence.Core.Spec.Assume
import Hence.Core.Exec.Build

/-! What the certificate of one contract says about its answers to another one.

A caller that knows the package of its callee may use more than the interface:
every answer is one that the specification of the callee gives in some valid
state. This is read off the certificate of the callee, so it is no assumption. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

/-! ### The results of a method have the declared types -/

namespace Spec
variable {p : Core.Spec} {c : Ctx}

/-- Every end of the flow returns values of these types. -/
def Flow.Typed (outs : List Slot) : Flow → Prop
  | .done r => accepts outs r.values = true
  | .fail _ | .stuck => True
  | .call _ _ k => ∀ s a, (k s a).Typed outs

private theorem finish_typed {first : Bool} {outs : List Slot} {vs : List Nat} {f : Frame} :
    (finish p first outs vs f).Typed outs := by
  unfold finish
  split
  · trivial
  next ok => split <;> first | trivial | exact Classical.not_not.mp ok

private theorem step_typed {outs : List Slot} {first : Bool} {f : Frame} {next : Frame → Flow} (st : Step)
    (ok : ∀ g, (next g).Typed outs) : (st.run p first c f next).Typed outs := by
  cases st <;> unfold Step.run <;> dsimp only
  all_goals
    repeat' first
      | trivial
      | exact ok _
      | (intro s a; dsimp only)
      | split

private theorem body_typed {outs : List Slot} {first : Bool} (body : Body) : ∀ {f : Frame}
    {back : List Nat → Frame → Flow} {next : Frame → Flow}, (∀ vs g, (back vs g).Typed outs) →
    (∀ g, (next g).Typed outs) → (body.run p first c f back next).Typed outs := by
  induction body with
  | stop => intro f back next _ hn; exact hn _
  | ret es => intro f back next hb _; rw [Body.run]; split; exact hb _ _; trivial
  | step _ _ st rest ih => intro f back next hb hn; rw [Body.run]; exact step_typed st fun g => ih hb hn
  | branch _ test yes no rest iy ino ir =>
    intro f back next hb hn
    rw [Body.run]
    split
    · trivial
    · exact ino hb fun g => ir hb hn
    · exact iy hb fun g => ir hb hn
  | inline _ _ _ args body rest ib ir =>
    intro f back next hb hn
    rw [Body.run]
    split
    · trivial
    · exact ib (fun vs g => ir hb hn) fun g => ir hb hn

theorem Flow.Typed.after {outs : List Slot} {g : Flow} {xs : List Exchange} : ∀ {f : Flow}, f.Typed outs →
    f.after xs = some g → g.Typed outs := by
  induction xs with
  | nil => intro f h e; cases f <;> cases e <;> exact h
  | cons x xs ih =>
    intro f h e
    cases f with
    | call q w k =>
      rw [Flow.after] at e
      split at e
      · exact ih (h _ _) e
      · contradiction
    | done | fail | stuck => cases e

/-- A method returns values of its result types. -/
theorem enter_typed {s : State} {sig : String} {args : List Nat} {m : Method}
    (found : p.methods.find? (·.canonical == sig) = some m) : (p.enter s c (.method sig args)).Typed m.outputs := by
  unfold Spec.enter
  dsimp only
  rw [found]
  dsimp only
  unfold Method.flow
  split
  · trivial
  split
  · trivial
  exact body_typed m.body (fun _ _ => finish_typed) fun _ => finish_typed

end Spec

/-! ### An answer of a certified contract -/

variable {P : Package} [H : Hash] {asked : List Bytes} {j : State} {f : Frame} {φ ψ : Phase} {vs : List Talk} {a : Outcome}

/-- A successful entry into a method returns an answer of the specification, whatever phase it found. -/
theorem Package.Acts.answers (h : P.Acts asked j f φ vs a ψ) (at_ : P.At asked (account f.owner j) φ)
    {sig : String} {args : List Nat} (asks : Abi.input P.spec f.data = .method sig args)
    {bs : Bytes} (exit : a.exit = .returned bs) :
    ∃ m values, P.spec.methods.find? (·.canonical == sig) = some m ∧ P.spec.Answers sig args values ∧
      Spec.accepts m.outputs values = true ∧ bs = Abi.encode m.outputs values := by
  cases h with
  | short _ e | static _ _ e | failed _ _ _ _ _ e => rw [e] at exit; cases exit
  | done r walk e =>
    rw [e] at exit
    cases exit
    rw [asks] at walk ⊢
    -- the flow is an ordinary entry in a valid state
    have ⟨s,valid,walk⟩ : ∃ s, Spec.Valid P.spec s ∧
        P.Walk asked f.owner (blockTime j) φ (P.spec.enter s (ctx j f) (.method sig args)) vs (.done r) := by
      match φ, at_.phase, walk with
      | .idle s, ⟨_,_,valid⟩, walk => exact ⟨s,valid,walk⟩
      | .busy none, _, walk => exact absurd (walk.failed rfl) nofun
      | .busy (some w), ⟨_,_,_,valid⟩, walk =>
        refine ⟨w.state,valid,?_⟩
        unfold Package.flow Package.turn Spec.reenter at walk
        dsimp only at walk
        split at walk
        · exact walk
        · exact absurd (walk.failed rfl) nofun
    obtain ⟨xs,done⟩ := walk.after
    cases found : P.spec.methods.find? (·.canonical == sig) with
    | none =>
      have : P.spec.enter s (ctx j f) (.method sig args) = .fail .empty := by unfold Spec.enter; dsimp only; rw [found]
      rw [this] at walk
      exact absurd (walk.failed rfl) nofun
    | some m =>
      refine ⟨m,r.values,rfl,⟨s,_,xs,r,valid,⟨_,done,rfl⟩,rfl⟩,(Spec.enter_typed found).after done,?_⟩
      unfold Abi.outputs
      dsimp only
      rw [found]; rfl

/-! ### The same values on the side of the caller -/

namespace Abi

/- A selector is a concrete Keccak hash. Nothing here depends on its value. -/
attribute [local irreducible] EVM.methodID

/-- Computed: an answer with these types can be read back without loss. -/
def plain (outs : List Spec.Slot) : Bool :=
  outs.all Slot.static && (Spec.flat outs).all fun s => fits s.wire

omit H in
private theorem encoded_length {ss : List Spec.Slot} {vs : List Nat} (len : ss.length = vs.length) :
    ((ss.zip vs).flatMap fun (s,v) => EVM.write (32 * Wire.words s.wire) v).length =
      32 * (ss.map fun s => Wire.words s.wire).sum := by
  induction ss generalizing vs with
  | nil => rfl
  | cons s ss ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      rw [List.zip_cons_cons,List.flatMap_cons,List.length_append,EVM.write_length,ih (Nat.succ.inj len),
        List.map_cons,List.sum_cons,Nat.mul_add]

omit H in
/-- The words of these values, and what they are read as. -/
private theorem encode_back {ss : List Spec.Slot} {vs : List Nat} (ok : plain ss = true)
    (typed : Spec.accepts ss vs = true) : (encode ss vs).length = 32 * words ss ∧
      values (Spec.flat ss) (split 32 (words ss) (encode ss vs)) = vs := by
  unfold plain at ok
  rw [Bool.and_eq_true] at ok
  unfold Spec.accepts at typed
  rw [Bool.and_eq_true,beq_iff_eq] at typed
  have same := encode_static ok.1 vs
  have back := values_encoded (Spec.flat ss) vs [] (List.all_eq_true.mp ok.2) typed.1 typed.2
  rw [List.append_nil,← same] at back
  exact ⟨by rw [same]; exact encoded_length typed.1,back⟩

omit H in
/-- The caller decodes exactly the values that the callee returned, if both know the same types. -/
theorem results_encode {outs : List Spec.Slot} {vs : List Nat} (ok : plain outs = true)
    (typed : Spec.accepts outs vs = true) (some_ : outs.map (·.wire) ≠ [.ack]) :
    results outs (encode outs vs) = some vs := by
  have ⟨size,back⟩ := encode_back ok typed
  unfold results
  rw [ite_eq_right fun h => some_ h.2.1,ite_eq_right (by omega)]
  exact congrArg some back

omit H in
/-- The callee reads the method and the arguments that the caller asked for. -/
theorem input_encode {p : Core.Spec} {m : Spec.Method} {args : List Nat} (mem : m ∈ p.methods)
    (apart : (p.methods.map fun m => EVM.methodID m.canonical).Nodup) (ok : plain m.inputs = true)
    (typed : Spec.accepts m.inputs args = true) :
    input p (EVM.write 4 (EVM.methodID m.canonical) ++ encode m.inputs args) = .method m.canonical args := by
  have ⟨size,back⟩ := encode_back ok typed
  have four := EVM.write_length 4 (EVM.methodID m.canonical)
  have sel : EVM.read 4 (EVM.write 4 (EVM.methodID m.canonical) ++ encode m.inputs args) = EVM.methodID m.canonical := by
    rw [read_front]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (EVM.methodID_lt _) (show (2:Nat)^32 = 256^4 by decide))
  have found : p.methods.find? (fun x => EVM.methodID x.canonical = EVM.methodID m.canonical) = some m := by
    generalize p.methods = ms at mem apart
    induction ms with
    | nil => cases mem
    | cons x xs ih =>
      rw [List.map_cons,List.nodup_cons] at apart
      by_cases e : EVM.methodID x.canonical = EVM.methodID m.canonical
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact List.find?_cons_of_pos (by simp)
        · exact absurd (e ▸ List.mem_map_of_mem mem) apart.1
      · rw [List.find?_cons_of_neg (by simpa using e)]
        rcases List.mem_cons.mp mem with rfl | mem
        · exact absurd rfl e
        · exact ih mem apart.2
  unfold input
  rw [ite_eq_right (fun e => by
    have := congrArg List.length e
    rw [List.length_append,four,List.length_nil] at this; omega)]
  unfold target
  rw [ite_eq_right (by rw [List.length_append,four]; omega),sel,found]
  dsimp only
  rw [ite_eq_right (by rw [List.length_append,four,size]; omega)]
  refine congrArg (Spec.Input.method m.canonical) (Eq.trans (congrArg (values _) ?_) back)
  unfold head split
  refine List.map_congr_left fun i _ => ?_
  rw [← List.drop_drop,show (EVM.write 4 (EVM.methodID m.canonical) ++ encode m.inputs args).drop 4 = encode m.inputs args from
    by have := List.drop_left (l₁ := EVM.write 4 (EVM.methodID m.canonical)) (l₂ := encode m.inputs args); rwa [four] at this]

end Abi

end Hence.Core
