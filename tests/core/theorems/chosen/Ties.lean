import Hence.Theory
open Hence.Core Spec
hence_import Switch from "../Switch.hence"
hence_together Twins with one : Switch, two : Switch
/-! Other ways to tie a token to the state, tried against the reading of the statement. The names are as in Chosen.lean. -/
abbrev Le (h : Life Switch.spec) (G : Group) (t : Address) := h.gain G t ≤ h.gain G t
theorem by_or_after (h : Life Switch.spec) (G : Group) (t : Address) : Le h G t ∨ t ≠ h.now.later := .inl (Int.le_refl _)
theorem by_not (h : Life Switch.spec) (G : Group) (t : Address) : ¬ (t = h.now.later ∧ ¬ Le h G t) := fun x => x.2 (Int.le_refl _)
theorem by_all_u (h : Life Switch.spec) (G : Group) (t : Address) (_ : ∀ u, u = h.now.later → t = u) : Le h G t := Int.le_refl _
theorem by_ex_u (h : Life Switch.spec) (G : Group) (t : Address) (_ : ∃ u, u = h.calls.length ∧ t = u) : Le h G t := Int.le_refl _
theorem by_chain (h : Life Switch.spec) (G : Group) (t u v w : Address) (_ : t = u + 0) (_ : v = w) (_ : u ≤ v) (_ : w < h.now.later) : Le h G t := Int.le_refl _
theorem by_mem_call (h : Life Switch.spec) (G : Group) : ∀ c ∈ h.calls, Le h G c.ctx.sender := fun _ _ => Int.le_refl _
theorem by_ex_call (h : Life Switch.spec) (G : Group) (t : Address) (_ : ∃ c ∈ h.calls, t = c.ctx.sender) : Le h G t := Int.le_refl _
theorem by_match (h : Life Switch.spec) (G : Group) : Le h G (match h.now.later with | 0 => h.now.first | _ => h.now.second) := Int.le_refl _
theorem by_pair (h : Life Switch.spec) (G : Group) : Le h G (h, h.now.first).1.now.later := Int.le_refl _
theorem by_list_life (h : Twins) (G : Group) : Le h.one G (([h.one,h.two][h.one.now.later]?).elim 0 (·.me)) := Int.le_refl _
theorem by_list_fixed (h : Twins) (G : Group) (l : List (Life Switch.spec)) (_ : l = [h.one,h.two]) : ∀ x ∈ l, Le h.one G x.me := fun _ _ => Int.le_refl _
opaque pick : Life Switch.spec → Address
theorem by_opaque (h : Life Switch.spec) (G : Group) : Le h G (pick h) := Int.le_refl _
theorem by_opaque_one (h : Twins) (G : Group) (t : Address) (_ : t = pick h.one) : Le h.one G t := Int.le_refl _
opaque same : Life Switch.spec → Address → Prop
theorem by_predicate (h : Twins) (G : Group) (t : Address) (_ : same h.one t) : Le h.one G t := Int.le_refl _
inductive Points (h : Life Switch.spec) : Address → Prop | a : h.now.later = 0 → Points h h.now.first | b : h.now.later ≠ 0 → Points h h.now.second
theorem by_inductive (h : Life Switch.spec) (G : Group) (t : Address) (_ : Points h t) : Le h G t := Int.le_refl _
theorem by_inductive_one (h : Twins) (G : Group) (t : Address) (_ : Points h.one t) : Le h.one G t := Int.le_refl _
structure Box where life : Life Switch.spec
theorem by_box (b : Box) (G : Group) : Le b.life G b.life.now.later := Int.le_refl _
theorem by_box_eq (h : Twins) (b : Box) (G : Group) (_ : b = ⟨if h.one.now.later = 0 then h.one else h.two⟩) : Le h.one G b.life.me := Int.le_refl _
theorem by_function_at (h : Life Switch.spec) (G : Group) (f : Nat → Address) (_ : f 0 = h.now.later) : Le h G (f 0) := Int.le_refl _
theorem by_subtype_life (h : Twins) (G : Group) (x : {x : Life Switch.spec // x = if h.one.now.later = 0 then h.one else h.two}) : Le h.one G x.1.me := Int.le_refl _
theorem by_choose (h : Life Switch.spec) (G : Group) (e : ∃ t : Address, t = h.now.later) : Le h G (Classical.choose e) := Int.le_refl _
theorem by_nonempty (h : Life Switch.spec) (G : Group) (e : Nonempty {t : Address // t = h.now.later}) : Le h G (Classical.choice e).1 := Int.le_refl _
theorem by_two (h g : Life Switch.spec) (G : Group) (_ : g = h) : Le h G g.now.later := Int.le_refl _
theorem by_two_me (h : Life Switch.spec) (g : Twins) (G : Group) (_ : h.me = if g.one.calls.length = 0 then g.one.me else g.two.me) : Le g.one G h.me := Int.le_refl _
theorem by_who (h : Twins) (G : Group) (i : Twins.Who) (_ : h.one.now.later = 0 ↔ i = .one) : Le h.one G (h.life i).me := Int.le_refl _
theorem by_whose_who (h : Twins) (G : Group) (i : Twins.Who) (_ : h.one.now.later = 0 ↔ i = .one) : (h.life i).gain G ether ≤ (h.life i).gain G ether := Int.le_refl _
theorem by_group (h : Life Switch.spec) (G H : Group) (_ : G = if h.now.later = 0 then H else []) (t : Address) (_ : t ∈ G) : Le h G t := Int.le_refl _
theorem by_conj (h : Life Switch.spec) (G : Group) : ∃ t : Address, Le h G t ∧ t = h.now.later := ⟨_,Int.le_refl _,rfl⟩
theorem by_ex_imp (h : Life Switch.spec) (G : Group) : ∃ t : Address, (h.now.later = 0 → t = 1) ∧ (h.now.later ≠ 0 → t = 2) ∧ Le h G t := by
  by_cases e : h.now.later = 0
  · exact ⟨1,fun _ => rfl,fun n => absurd e n,Int.le_refl _⟩
  · exact ⟨2,fun n => absurd n e,fun _ => rfl,Int.le_refl _⟩
theorem by_sum (h : Life Switch.spec) (G : Group) : ((List.range h.now.later).map fun t => h.gain G t).sum = ((List.range h.now.later).map fun t => h.gain G t).sum := rfl
theorem by_by_gain_sum (h : Life Switch.spec) (G : Group) (t u : Address) (_ : (t : Int) = h.gain G u) : Le h G t := Int.le_refl _
theorem by_after (h : Life Switch.spec) (G : Group) (n : Nat) (_ : n = h.calls.length) : h.gainAfter n G n ≤ h.gainAfter n G n := Int.le_refl _
structure Early where
  life : Life Switch.spec
  none : life.calls = []
open Classical in
theorem by_early (h : Twins) (G : Group) : Le h.one G (if ∃ y : Early, h.one = y.life then h.one.start.first else h.one.start.second) := Int.le_refl _
open Classical in
theorem by_early_whose (h : Twins) (G : Group) : Le (if ∃ y : Early, h.one = y.life then h.one else h.two) G ether := Int.le_refl _
open Classical in
theorem by_early_premise (h : Twins) (G : Group) (t : Address) (_ : t = if ∃ y : Early, h.one = y.life then h.one.me else h.two.me) : Le h.one G t := Int.le_refl _
open Classical in
theorem by_point (h : Twins) (G : Group) : Le h.one G (if h.one = Classical.choice ⟨h.one⟩ then h.one.me else h.two.me) := Int.le_refl _
theorem fix_const (h : Life Switch.spec) (G : Group) : h.now.later = 0 → Le h G 5 := fun _ => Int.le_refl _
theorem fix_other_var (h : Life Switch.spec) (G : Group) (t u : Address) (_ : u = h.now.later) (_ : t ≠ ether) : Le h G t := Int.le_refl _
theorem fix_same_life (h : Twins) (G : Group) (x : Life Switch.spec) (_ : x = h.one) : Le h.one G x.me := Int.le_refl _
theorem fix_after (h : Life Switch.spec) (G : Group) (n : Nat) (_ : n = h.calls.length) : h.gainAfter n G ether ≤ h.gainAfter n G ether := Int.le_refl _
/-! The whole state goes to a word that picks the token. The state at the start never changes, the one now does. -/
def picked : Switch.State → Address | ⟨a,b,later⟩ => if later = 0 then a else b
theorem by_now_picked (h : Life Switch.spec) (G : Group) : Le h G (picked h.now) := Int.le_refl _
theorem fix_start_picked (h : Life Switch.spec) (G : Group) : Le h G (picked h.start) := Int.le_refl _
opaque read : Switch.State → Address
theorem by_now_read (h : Life Switch.spec) (G : Group) : Le h G (read h.now) := Int.le_refl _
theorem fix_start_read (h : Life Switch.spec) (G : Group) : Le h G (read h.start) := Int.le_refl _
theorem by_start_whose (h : Twins) (G : Group) : ∃ x : Life Switch.spec, x = (if h.one.now.later = 0 then h.one else h.two) ∧ Le h.one G (read x.start) :=
  ⟨_,rfl,Int.le_refl _⟩
