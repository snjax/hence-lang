import Hence.Theory
open Hence.Core Spec
hence_import Switch from "../Switch.hence"
hence_import Table from "../Table.hence"
hence_together Both with switch : Switch, table : Table
hence_together Twins with one : Switch, two : Switch
hence_import Still from "../Still.hence"
/-! In a name that begins with `by_` the state decides which token is meant, and `later` or `which` can change. The names with `fix_` mean one
token in the whole history. -/
def coin (s : Switch.State) : Address := if s.later = 0 then s.first else s.second
def Safe (h : Life Switch.spec) (G : Group) (t : Address) : Prop := h.gain G t ≤ h.gain G t
def held (h : Life Switch.spec) : Life Switch.spec := h
def busy (h : Life Switch.spec) : Bool := h.calls.length != 0
structure Good (h : Life Switch.spec) (G : Group) (t : Address) : Prop where
  fair : h.gain G t ≤ h.gain G t
theorem one (h : Life Switch.spec) (G : Group) : h.now.later = 0 → h.gain G h.now.first ≤ 0 := by auto_hence
theorem two (h : Life Switch.spec) (G : Group) : h.gain G h.now.second ≤ 0 := by auto_hence
theorem by_word (h : Life Switch.spec) (G : Group) : h.gain G (coin h.now) ≤ 0 := by
  unfold coin; split
  · exact one h G ‹_›
  · exact two h G
theorem by_choice (h : Life Switch.spec) (G : Group) : h.gain G (if h.now.later = 0 then h.now.first else h.now.second) ≤ 0 := by_word h G
theorem by_premise (h : Life Switch.spec) (G : Group) : ∀ t, t = coin h.now → h.gain G t ≤ 0 := by rintro _ rfl; exact by_word h G
theorem by_two_premises (h : Life Switch.spec) (G : Group) (t u : Address) (a : u = coin h.now) (b : t = u) : h.gain G t ≤ 0 := by subst b a; exact by_word h G
theorem by_definition (h : Life Switch.spec) (G : Group) : Safe h G (coin h.now) := Int.le_refl _
theorem by_function (h : Life Switch.spec) (G : Group) : (fun t => h.gain G t ≤ 0) (coin h.now) := by_word h G
theorem by_let (h : Life Switch.spec) (G : Group) : let t := coin h.now; h.gain G t ≤ 0 := by_word h G
theorem by_exists (h : Life Switch.spec) (G : Group) : ∃ t, t = coin h.now ∧ h.gain G t ≤ 0 := ⟨_,rfl,by_word h G⟩
theorem by_list (h : Life Switch.spec) (G : Group) : ∀ t ∈ [coin h.now], h.gain G t ≤ 0 := by simpa using by_word h G
theorem by_type (h : Life Switch.spec) (G : Group) (t : {t // t = coin h.now}) : h.gain G t.1 ≤ 0 := by obtain ⟨_,rfl⟩ := t; exact by_word h G
theorem by_structure (h : Life Switch.spec) (G : Group) : Good h G (coin h.now) := ⟨Int.le_refl _⟩
theorem by_calls (h : Life Switch.spec) (G : Group) : h.gain G (if h.calls.length = 0 then h.now.first else h.now.second) ≤ h.gain G (if h.calls.length = 0 then h.now.first else h.now.second) := Int.le_refl _
theorem by_state (_ : Life Switch.spec) : @Spec.NoArbitrage Switch.spec Switch.model [coin,fun s => s.second] := by sorry
theorem by_other (h : Both) (G : Group) : h.table.gain G (coin h.switch.now) ≤ h.table.gain G (coin h.switch.now) := Int.le_refl _
theorem by_key (h : Life Table.spec) (G : Group) : h.gain G (h.now.token h.now.which) ≤ h.gain G (h.now.token h.now.which) := Int.le_refl _
theorem by_life (h : Twins) (G : Group) : ∃ x : Life Switch.spec, x = (if h.one.now.later = 0 then h.one else h.two) ∧ h.one.gain G x.me ≤ h.one.gain G x.me := ⟨_,rfl,Int.le_refl _⟩
theorem by_life_address (h : Twins) (x : Life Switch.spec) (G : Group) : x.me = (if h.one.now.later = 0 then h.one.me else h.two.me) → h.one.gain G x.me ≤ h.one.gain G x.me := fun _ => Int.le_refl _
theorem by_life_start (h : Twins) (G : Group) : ∃ x : Life Switch.spec, x = (if h.one.now.later = 0 then h.one else h.two) ∧ h.one.gain G x.start.first ≤ h.one.gain G x.start.first := ⟨_,rfl,Int.le_refl _⟩
theorem by_first_life (x : Life Switch.spec) (h : Twins) (G : Group) : x = (if h.one.now.later = 0 then h.one else h.two) → h.one.gain G x.me ≤ h.one.gain G x.me := fun _ => Int.le_refl _
theorem by_two_lives (h : Twins) (G : Group) (x : Life Switch.spec) (_ : h.one.now.later = 0 → x = h.one) (_ : h.one.now.later ≠ 0 → x = h.two) : h.one.gain G x.me ≤ h.one.gain G x.me := Int.le_refl _
theorem by_two_cases (h : Life Switch.spec) (G : Group) (t : Address) (_ : h.now.later = 0 → t = h.now.first) (_ : h.now.later ≠ 0 → t = h.now.second) : h.gain G t ≤ h.gain G t := Int.le_refl _
theorem by_either (h : Life Switch.spec) (G : Group) : ∀ t, (h.now.later = 0 ∧ t = h.now.first ∨ h.now.later ≠ 0 ∧ t = h.now.second) → h.gain G t ≤ h.gain G t := fun _ _ => Int.le_refl _
theorem by_index (h : Twins) (G : Group) : ∃ i : Twins.Who, i = (if h.one.now.later = 0 then .one else .two) ∧ h.one.gain G (h.life i).me ≤ h.one.gain G (h.life i).me := ⟨_,rfl,Int.le_refl _⟩
theorem by_fixed_field (h : Twins) (G : Group) : ∃ s : Switch.State, s = (if h.one.now.later = 0 then h.one.now else h.two.now) ∧ h.one.gain G s.second ≤ h.one.gain G s.second := ⟨_,rfl,Int.le_refl _⟩
theorem by_gain (h : Life Switch.spec) (G : Group) : ∀ t, t = (if h.gain G ether ≤ 0 then h.now.first else h.now.second) → h.gain G t ≤ h.gain G t := fun _ _ => Int.le_refl _
theorem by_calls_of_one (h : Twins) (G : Group) : ∀ t, t = (if h.one.calls.length = 0 then h.one.me else h.two.me) → h.one.gain G t ≤ h.one.gain G t := fun _ _ => Int.le_refl _
theorem by_calls_of_any (h : Twins) (G : Group) (i : Twins.Who) : h.one.gain G (if (h.life i).calls.length = 0 then h.one.me else h.two.me) ≤ h.one.gain G (if (h.life i).calls.length = 0 then h.one.me else h.two.me) := Int.le_refl _
theorem by_state_of_one (h : Twins) (G : Group) : ∀ t, (h.one.now = h.one.start → t = h.one.me) → (h.one.now ≠ h.one.start → t = h.two.me) → h.one.gain G t ≤ h.one.gain G t := fun _ _ _ => Int.le_refl _
theorem by_others_of_one (h : Twins) (G : Group) (t : Address) (_ : h.one.others G = [] → t = h.one.me) (_ : h.one.others G ≠ [] → t = h.two.me) : h.one.gain G t ≤ h.one.gain G t := Int.le_refl _
theorem by_outside_of_one (h : Twins) (G : Group) : ∃ t, t = (if h.one.outside G = [] then h.one.me else h.two.me) ∧ h.one.gain G t ≤ h.one.gain G t := ⟨_,rfl,Int.le_refl _⟩
theorem by_own_word (h : Twins) (G : Group) : ∀ t, t = (if busy h.one then h.one.me else h.two.me) → h.one.gain G t ≤ h.one.gain G t := fun _ _ => Int.le_refl _
theorem by_number (h : Life Switch.spec) (G : Group) : ∀ n t, n = h.calls.length → t = n → h.gain G t ≤ h.gain G t := fun _ _ _ _ => Int.le_refl _
theorem by_range (h : Life Switch.spec) (G : Group) : ∀ n, n = h.calls.length → ∀ t : Fin n, h.gain G t.val ≤ h.gain G t.val := fun _ _ _ => Int.le_refl _
theorem by_nothing_written (h : Life Still.spec) (G : Group) : ∀ t, t = (if h.calls.length = 0 then h.now.first else h.now.second) → h.gain G t ≤ h.gain G t := fun _ _ => Int.le_refl _
theorem by_whose (h : Twins) (G : Group) : ∃ x : Life Switch.spec, x = (if h.one.now.later = 0 then h.one else h.two) ∧ x.gain G ether ≤ x.gain G ether := ⟨_,rfl,Int.le_refl _⟩
theorem fix_life (h : Twins) (G : Group) : ∃ x : Life Switch.spec, x = h.two ∧ (h.one.now.later = 0 → h.one.gain G x.me ≤ h.one.gain G x.me) := ⟨_,rfl,fun _ => Int.le_refl _⟩
theorem fix_any_life (h : Twins) (G : Group) (x : Life Switch.spec) : h.one.now.later = 0 → h.one.gain G x.me ≤ h.one.gain G x.me := fun _ => Int.le_refl _
theorem fix_others (h : Twins) (G : Group) (_ : h.one.others G = []) : h.one.gain G h.two.me ≤ h.one.gain G h.two.me := Int.le_refl _
theorem fix_other_number (h : Twins) (G : Group) : ∀ n t, n = h.one.calls.length → t = h.two.me → h.one.gain G t ≤ h.one.gain G t := fun _ _ _ _ => Int.le_refl _
theorem fix_index (h : Twins) (G : Group) : ∀ i : Twins.Who, h.one.now.later = 0 → h.one.gain G (h.life i).me ≤ h.one.gain G (h.life i).me := fun _ _ => Int.le_refl _
theorem fix_alone (h : Life Switch.spec) (G : Group) (_ : h.others G = []) : h.now.later = 0 → h.gain G h.start.first ≤ h.gain G ether + h.gain G h.start.first - h.gain G ether := fun _ => by omega
theorem fix_field (h : Life Switch.spec) (G : Group) : h.gain G h.now.second ≤ 0 := two h G
theorem fix_premise (h : Life Switch.spec) (G : Group) : ∀ t, t = h.now.second → h.gain G t ≤ 0 := by rintro _ rfl; exact two h G
theorem fix_start (h : Life Switch.spec) (G : Group) : h.gain G (coin h.start) ≤ h.gain G (coin h.start) := Int.le_refl _
theorem fix_start_key (h : Life Table.spec) (G : Group) : h.gain G (h.start.token h.start.which) ≤ h.gain G (h.start.token h.start.which) := Int.le_refl _
theorem fix_start_premise (h : Life Switch.spec) (G : Group) : ∀ t, t = h.start.first → t ≠ h.me → h.gain G t ≤ h.gain G t := fun _ _ _ => Int.le_refl _
theorem fix_every (h : Life Switch.spec) (G : Group) (t : Address) (_ : t ≠ ether) : h.now.later = 0 → h.gain G t ≤ h.gain G t := fun _ => Int.le_refl _
theorem fix_key (h : Life Table.spec) (G : Group) (k : Nat) : h.gain G (h.now.token k) ≤ h.gain G (h.now.token k) := Int.le_refl _
theorem fix_other (h : Both) (G : Group) : h.table.gain G h.switch.me ≤ h.table.gain G h.switch.me := Int.le_refl _
theorem fix_name (h : Life Switch.spec) (G : Group) : h.gain G (held h).now.second ≤ 0 := two h G
