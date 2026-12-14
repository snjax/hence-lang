import FormalEVM.DSL.Semantics

namespace FormalEVM.DSL

/- Necessary conditions on a decoded success. This projection lets proofs
   invert long unguarded methods without exploring every early failure.
   At a conditional rule it stops rather than assuming a branch is taken. -/
def Required (c : Context) (seen : List Nat) (pending : List Reply) : List Rule → Prop
  | [] => pending = []
  | ⟨_::_,_⟩::_ => True
  | ⟨[],.require p _⟩::rs =>
    p.eval {c with responses := seen} = some 1 ∧ Required c seen pending rs
  | ⟨[],.call i⟩::rs =>
    (wireArgs {c with responses := seen} i.method.inputs i.args).isSome = true ∧
    ∃ n rest, pending = .returned n :: rest ∧ Required c (seen ++ [n]) rest rs
  | ⟨[],.enterTransient⟩::rs | ⟨[],.emit _⟩::rs | ⟨[],.write ..⟩::rs => c.static = false ∧ Required c seen pending rs
  | ⟨[],.check _⟩::rs => Required c seen pending rs

variable {c : Context} {f g : Frame} {rs : List Rule}

theorem Frame.live (steps : rs.foldlM (Frame.step c) f = some g)
    (ok : g.stopped = none) : f.stopped = none := by
  cases stopped : f.stopped with
  | none => rfl
  | some err =>
    have stays (xs : List Rule) : xs.foldlM (Frame.step c) f = some f := by
      induction xs with
      | nil => rfl
      | cons _ _ ih => simp [List.foldlM,Frame.step,stopped,ih]
    rw [stays] at steps
    cases steps
    rw [ok] at stopped
    contradiction

private theorem interact_required {i : Interaction} (ok : g.stopped = none)
    (exec : f.interact {c with responses := f.responses} i = some g)
    (tail : Required c g.responses g.pending rs) :
    Required c f.responses f.pending (⟨[],.call i⟩::rs) := by
  simp only [Required]
  unfold Frame.interact at exec
  simp only [Option.pure_def] at exec
  split at exec
  · split at exec
    · split at exec
      · split at exec
        · split at exec
          · cases exec
            exact ⟨by simp [*],_,_,by assumption,tail⟩
          · cases exec; simp [Frame.fail] at ok
        · cases exec; simp [Frame.fail] at ok
      · contradiction
    · cases exec; simp [Frame.fail] at ok
  · cases exec; simp [Frame.fail] at ok

theorem Required.of_steps (steps : rs.foldlM (Frame.step c) f = some g)
    (ok : g.stopped = none) (done : g.pending = []) :
    Required c f.responses f.pending rs := by
  induction rs generalizing f with
  | nil => cases steps; exact done
  | cons r rs ih =>
    have live := Frame.live steps ok
    cases h : Frame.step c f r with
    | none => simp [List.foldlM,h] at steps
    | some j =>
      simp [List.foldlM,h] at steps
      have next := Frame.live steps ok
      specialize ih steps
      rcases r with ⟨guards,rule⟩
      cases guards with
      | cons => exact True.intro
      | nil =>
        simp [Frame.step,live,enabled] at h
        cases rule with
        | call i => exact interact_required next h ih
        | check e =>
          simp [Frame.apply] at h
          split at h <;> cases h <;> exact ih
        | require p why =>
          simp [Frame.apply] at h
          split at h <;> cases h <;> try simp [Frame.fail] at next
          exact ⟨by assumption,ih⟩
        | enterTransient =>
          simp [Frame.apply] at h
          split at h
          · cases h; simp [Frame.fail] at next
          · cases h; exact ⟨by simp_all,ih⟩
        | emit n | write e k =>
          simp [Frame.apply] at h
          split at h
          · cases h; simp [Frame.fail] at next
          · split at h <;> cases h <;> exact ⟨by simp_all,ih⟩

variable {m : Method} {replies : List Reply} {p : Plan} {n : Nat}

theorem Method.required (exec : m.execute c replies = some p) (returned : p.result = .success n) :
    m.toSignature.accepts c.args = true ∧ Required c [] replies m.body := by
  cases h : m.toSignature.accepts c.args with
  | false =>
    cases replies <;> simp [Method.execute,h] at exec
    cases exec
    contradiction
  | true =>
    refine ⟨rfl,?_⟩
    cases steps : m.body.foldlM (Frame.step c) {pending := replies} with
    | none => simp [Method.execute,h,steps] at exec
    | some g =>
      simp [Method.execute,h,steps] at exec
      obtain ⟨done,rfl⟩ := exec
      have ok : g.stopped = none := by
        cases stopped : g.stopped with
        | none => rfl
        | some => simp [Frame.close,stopped] at returned
      exact Required.of_steps steps ok done

end FormalEVM.DSL
