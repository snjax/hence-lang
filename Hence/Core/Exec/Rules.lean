import Hence.Core.Exec.Attr
import Hence.Core.Exec.Quote

/-! Rewrite rules of the condition prover. None of them mentions a contract. -/
namespace Hence.Core
open EVM

/-! ### Flows

The equations of `Spec.Meaning` with their matches replaced by two functions
that have rules of their own. -/
namespace Spec

def pick {α : Type} (o : Option Nat) (none zero more : α) : α :=
  match o with
  | .none => none
  | some 0 => zero
  | some _ => more

def given {α β : Type} (o : Option α) (none : β) (some : α → β) : β :=
  match o with
  | .none => none
  | .some a => some a

noncomputable def settle (vs : List Nat) (logs : List Log) : Commit → Flow
  | .ok t => .done ⟨t,vs,logs⟩
  | .fail => .fail .empty
  | .stuck => .stuck

variable {p : Core.Spec} {first : Bool} {c : Ctx} {f : Frame} {next : Frame → Flow}

@[core_flow] theorem pick_none {α : Type} (n z m : α) : pick none n z m = n := rfl
@[core_flow] theorem pick_some {α : Type} (v : Nat) (n z m : α) :
    pick (some v) n z m = if v = 0 then z else m := by cases v <;> rfl
@[core_flow] theorem pick_ite {α : Type} (q : Prop) [Decidable q] (a b : Option Nat) (n z m : α) :
    pick (if q then a else b) n z m = if q then pick a n z m else pick b n z m := by split <;> rfl
@[core_flow] theorem given_none {α β : Type} (n : β) (k : α → β) : given none n k = n := rfl
@[core_flow] theorem given_some {α β : Type} (a : α) (n : β) (k : α → β) :
    given (some a) n k = k a := rfl
@[core_flow] theorem given_ite {α β : Type} (q : Prop) [Decidable q] (a b : Option α) (n : β)
    (k : α → β) : given (if q then a else b) n k = if q then given a n k else given b n k := by
  split <;> rfl

@[core_flow] theorem bool_num (q : Prop) [Decidable q] : ((if q then 1 else 0) = 0) ↔ ¬ q := by
  split <;> simp_all

@[core_flow] theorem run_stop (back : List Nat → Frame → Flow) :
    Body.stop.run p first c f back next = next f := rfl
@[core_flow] theorem run_ret (es : List Expr) (back : List Nat → Frame → Flow) :
    (Body.ret es).run p first c f back next =
      given (f.evalAll c es) (.fail .empty) (back · f) := by
  rw [Body.run]; cases f.evalAll c es <;> rfl
@[core_flow] theorem run_step (n : Nat) (names : List String) (st : Step) (rest : Body) (back : List Nat → Frame → Flow) :
    (Body.step n names st rest).run p first c f back next =
      st.run p first c f fun g => rest.run p first c g back next := rfl
@[core_flow] theorem run_branch (n : Nat) (t : Expr) (yes no rest : Body)
    (back : List Nat → Frame → Flow) :
    (Body.branch n t yes no rest).run p first c f back next =
      pick (f.eval c t) (.fail .empty)
        (no.run p first c f back fun g => rest.run p first c {g with env := f.env} back next)
        (yes.run p first c f back fun g => rest.run p first c {g with env := f.env} back next) := by
  rw [Body.run]; cases f.eval c t with
  | none => rfl
  | some v => cases v <;> rfl
@[core_flow] theorem run_inline (n : Nat) (name : String) (names : List String) (args : List Expr) (body rest : Body)
    (back : List Nat → Frame → Flow) :
    (Body.inline n name names args body rest).run p first c f back next =
      given (f.evalAll c args) (.fail .empty) fun vs => body.run p first c {f with env := vs}
        (fun vs g => rest.run p first c {g with env := f.env ++ vs} back next)
        (fun g => rest.run p first c {g with env := f.env ++ []} back next) := by
  rw [Body.run]; cases f.evalAll c args <;> rfl

@[core_flow] theorem step_bind (e : Expr) : (Step.bind e).run p first c f next =
    given (f.eval c e) (.fail .empty) fun v => next (f.bind [v]) := by
  unfold Step.run; dsimp only; cases f.eval c e <;> rfl
@[core_flow] theorem step_require (t : Expr) (why : Reason) :
    (Step.require t why).run p first c f next =
      pick (f.eval c t) (.fail .empty) (.fail (why.eval p f c)) (next f) := by
  unfold Step.run; dsimp only; cases f.eval c t with
  | none => rfl
  | some v => cases v <;> rfl
@[core_flow] theorem step_write (t : String) (ks : List Expr) (ch : Change) :
    (Step.write t ks ch).run p first c f next =
      given (f.evalAll c ks) (.fail .empty) fun ks => given (ch.eval f c) (.fail .empty) fun d =>
        next {f with updates := f.updates ++ [⟨t,ks,d⟩]} := by
  unfold Step.run; dsimp only
  cases f.evalAll c ks <;> cases ch.eval f c <;> rfl
@[core_flow] theorem step_emit (e : String) (es : List Expr) :
    (Step.emit e es).run p first c f next =
      given (f.evalAll c es) (.fail .empty) fun vs =>
        given (p.events.find? (·.name == e)) (.fail .empty) fun d =>
          if accepts (d.inputs.map Prod.fst) vs then next {f with logs := f.logs ++ [⟨e,vs⟩]}
          else .fail .empty := by
  unfold Step.run; dsimp only
  cases f.evalAll c es <;> cases p.events.find? (·.name == e) <;> rfl

@[core_flow] theorem finish_eq (outs : List Slot) (vs : List Nat) : finish p first outs vs f =
    if accepts outs vs then settle vs f.logs (commit p first f.state f.updates) else .fail .empty := by
  unfold finish
  by_cases h : accepts outs vs = true
  · rw [ite_eq_right (by simp [h]),ite_eq_left h]
    cases commit p first f.state f.updates <;> rfl
  · rw [ite_eq_left h,ite_eq_right h]

/-! ### Final states -/

/-- The places that either side mentions. -/
def touched (us : List Update) : List (String × List Nat) := us.map fun u => (u.table,u.keys)

theorem deltas_none {us : List Update} {t : String} {ks : List Nat}
    (h : (t,ks) ∉ touched us) : deltas us t ks = [] := by
  unfold deltas
  rw [List.filter_eq_nil_iff.mpr ?_]
  · rfl
  intro u mem hit
  simp only [Bool.and_eq_true,beq_iff_eq] at hit
  exact h (List.mem_map.mpr ⟨u,mem,by rw [hit.1,hit.2]⟩)

theorem commit_nil {s : State} : commit p false s [] = .ok s := by
  unfold commit; rw [ite_eq_left ⟨rfl,rfl⟩]

/-- Updates without an unknown. -/
theorem commit_direct {s t : State} {us : List Update} (some_ : us ≠ [])
    (calm : ∀ u ∈ us, clash (deltas us u.table u.keys) = false)
    (covered : ∀ u ∈ us, funded (deltas us u.table u.keys) (s u.table u.keys) = true)
    (known : ∀ u ∈ us, solved (deltas us u.table u.keys) = false)
    (state : s.update us = t) (valid : Valid p t)
    (keeps : first = true ∨ ∀ i ∈ p.invariants, i.rule.Keeps s t) :
    commit p first s us = .ok t := by
  have changes : Changes us s t := by
    intro table keys
    dsimp only
    by_cases touch : (table,keys) ∈ touched us
    · obtain ⟨u,mem,eq⟩ := List.mem_map.mp touch
      cases eq
      rw [ite_eq_right (by rw [known u mem]; decide),← state]
      rfl
    · rw [deltas_none touch,← state]
      simp only [solved,List.any_nil,Bool.false_eq_true,↓reduceIte,State.update,deltas_none touch]
  unfold commit
  rw [ite_eq_right (fun h => some_ h.1),
    ite_eq_right (by simpa [List.any_eq_true] using fun u m => calm u m),
    ite_eq_right (by simpa [List.all_eq_true] using fun u m => covered u m),
    ite_eq_right (by simpa [List.any_eq_true] using fun u m => known u m)]
  dsimp only
  rw [state,ite_eq_right (not_not_intro valid.1),ite_eq_left ⟨changes,valid,keeps⟩]

/-- A debit that the value at entry does not cover. -/
theorem commit_short {s : State} {us : List Update}
    (calm : ∀ u ∈ us, clash (deltas us u.table u.keys) = false)
    (open_ : ∃ u ∈ us, funded (deltas us u.table u.keys) (s u.table u.keys) = false) :
    commit p first s us = .fail := by
  obtain ⟨u,mem,no⟩ := open_
  unfold commit
  rw [ite_eq_right (fun h => by rw [h.1] at mem; cases mem),
    ite_eq_right (by simpa [List.any_eq_true] using fun u m => calm u m),ite_eq_left]
  intro all
  have := List.all_eq_true.mp all u mem
  rw [no] at this
  cases this

end Spec

namespace Exec
open Spec

variable {σ : Val}

theorem post_none [Hash] {rows : List Row} {s : State} {t : String} {ks : List Nat}
    (h : ∀ r ∈ rows, ¬ (t = r.table ∧ ks = r.keys.map (W.den σ))) : post σ rows s t ks = s t ks := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    change (if t = r.table ∧ ks = r.keys.map (W.den σ) then _ else post σ rows s t ks) = _
    rw [ite_eq_right (h r List.mem_cons_self)]
    exact ih fun x m => h x (List.mem_cons_of_mem _ m)

/-- Two final states agree if they agree wherever one of them changed. -/
theorem update_post [Hash] {rows : List Row} {s : State} {us : List Update}
    (h : ∀ x ∈ touched us ++ rows.map (fun r => (r.table,r.keys.map (W.den σ))),
      result (deltas us x.1 x.2) (s x.1 x.2) = post σ rows s x.1 x.2) :
    s.update us = post σ rows s := by
  funext t ks
  by_cases a : (t,ks) ∈ touched us ++ rows.map (fun r => (r.table,r.keys.map (W.den σ)))
  · exact h _ a
  · simp only [List.mem_append,not_or] at a
    rw [post_none fun r mem hit => a.2 (List.mem_map.mpr ⟨r,mem,by rw [hit.1,hit.2]⟩)]
    unfold State.update
    rw [deltas_none a.1]
    rfl

/-! ### Words -/

section
variable [H : Hash] (σ : Val) (a b : W)

@[core_word] theorem lt_true : (W.bin .lt a b).den σ ≠ 0 ↔ a.den σ < b.den σ :=
  (not_congr (flag_zero _)).trans Classical.not_not
@[core_word] theorem lt_false : (W.bin .lt a b).den σ = 0 ↔ b.den σ ≤ a.den σ :=
  (flag_zero _).trans Nat.not_lt
@[core_word] theorem gt_true : (W.bin .gt a b).den σ ≠ 0 ↔ b.den σ < a.den σ :=
  (not_congr (flag_zero _)).trans Classical.not_not
@[core_word] theorem gt_false : (W.bin .gt a b).den σ = 0 ↔ a.den σ ≤ b.den σ :=
  (flag_zero _).trans Nat.not_lt
@[core_word] theorem eq_true : (W.bin .eq a b).den σ ≠ 0 ↔ a.den σ = b.den σ :=
  (not_congr (flag_zero _)).trans Classical.not_not
@[core_word] theorem eq_false : (W.bin .eq a b).den σ = 0 ↔ ¬ a.den σ = b.den σ := flag_zero _
@[core_word] theorem iszero_true : (W.un .iszero a).den σ ≠ 0 ↔ a.den σ = 0 :=
  (not_congr (flag_zero _)).trans Classical.not_not
@[core_word] theorem iszero_false : (W.un .iszero a).den σ = 0 ↔ a.den σ ≠ 0 := flag_zero _
@[core_word] theorem or_false : (W.bin .or a b).den σ = 0 ↔ a.den σ = 0 ∧ b.den σ = 0 := by
  rw [W.den]; exact Nat.or_eq_zero_iff
@[core_word] theorem or_true : (W.bin .or a b).den σ ≠ 0 ↔ a.den σ ≠ 0 ∨ b.den σ ≠ 0 := by
  rw [ne_eq,or_false]; exact Decidable.not_and_iff_not_or_not
@[core_word] theorem shr_false (n : Nat) (h : n < 256) :
    (W.bin .shr (.lit n) a).den σ = 0 ↔ a.den σ < 2^n := by
  rw [W.den,Bin.eval,W.den,Nat.mod_eq_of_lt (Nat.lt_trans h (by decide)),Nat.shiftRight_eq_div_pow,
    Nat.div_eq_zero_iff]
  have := Nat.two_pow_pos n
  omega
@[core_word] theorem shr_true (n : Nat) (h : n < 256) :
    (W.bin .shr (.lit n) a).den σ ≠ 0 ↔ 2^n ≤ a.den σ := by
  rw [ne_eq,shr_false σ a n h,Nat.not_lt]

omit H in
theorem ite_congr' {α : Type} {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (x y : α) :
    (if p then x else y) = if q then x else y := by
  by_cases e : p
  · rw [ite_eq_left e,ite_eq_left (h.mp e)]
  · rw [ite_eq_right e,ite_eq_right (mt h.mpr e)]

@[core_word] theorem lt_value : (W.bin .lt a b).den σ = if a.den σ < b.den σ then 1 else 0 :=
  ite_congr' Iff.rfl 1 0
@[core_word] theorem gt_value : (W.bin .gt a b).den σ = if b.den σ < a.den σ then 1 else 0 :=
  ite_congr' Iff.rfl 1 0
@[core_word] theorem eq_value : (W.bin .eq a b).den σ = if a.den σ = b.den σ then 1 else 0 :=
  ite_congr' Iff.rfl 1 0
@[core_word] theorem iszero_value : (W.un .iszero a).den σ = if a.den σ = 0 then 1 else 0 :=
  ite_congr' Iff.rfl 1 0
@[core_word] theorem add_value : (W.bin .add a b).den σ = (a.den σ + b.den σ) % modulus := rfl
@[core_word] theorem sub_value :
    (W.bin .sub a b).den σ = (a.den σ + modulus - b.den σ) % modulus := rfl
@[core_word] theorem mul_value : (W.bin .mul a b).den σ = (a.den σ * b.den σ) % modulus := rfl
@[core_word] theorem div_value : (W.bin .div a b).den σ = a.den σ / b.den σ := rfl
@[core_word] theorem ite_value (c : W) :
    (W.ite c a b).den σ = if c.den σ = 0 then b.den σ else a.den σ := by rw [W.den]
@[core_word] theorem lit_value (n : Nat) : (W.lit n).den σ = n % modulus := by rw [W.den]
@[core_word] theorem var_value (i : Nat) : (W.var i).den σ = σ.var i := by rw [W.den]
@[core_word] theorem caller_value : W.caller.den σ = σ.frame.sender.val := by rw [W.den]
@[core_word] theorem self_value : W.self.den σ = σ.frame.owner.val := by rw [W.den]
@[core_word] theorem value_value : W.value.den σ = σ.frame.value := by rw [W.den]
@[core_word] theorem time_value : W.time.den σ = σ.base.ledger.state.timestamp.val := by rw [W.den]
@[core_word] theorem size_value : (W.size .data).den σ = σ.frame.data.length := by rw [W.den]; rfl
@[core_word] theorem arg_value (off : Nat) :
    (W.word .data off).den σ = read 32 (σ.frame.data.drop off) := by rw [W.den]; rfl

end

end Exec
end Hence.Core
