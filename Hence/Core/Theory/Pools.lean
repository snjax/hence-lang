import Hence.Core.Theory.Words

/-! A pool of two tokens whose product of reserves never falls has no arbitrage. -/
namespace Hence.Core.Spec
variable {p : Core.Spec}

theorem Run.split {me : Nat} {s t : State} {cs : List Call} (h : Run p me s cs t) (n : Nat) :
    ∃ u, Run p me s (cs.take n) u ∧ Run p me u (cs.drop n) t := by
  induction h generalizing n with
  | nil s => exact ⟨s,by simpa using .nil s,by simpa using .nil s⟩
  | cons fits rest ih =>
    cases n with
    | zero => exact ⟨_,.nil _,.cons fits rest⟩
    | succ n => obtain ⟨u,a,b⟩ := ih n; exact ⟨u,.cons fits a,b⟩

/-- `A` and `B` hold the tokens, `X` and `Y` count the reserves, and `I` is what is always true of the pool. `books` says that a
    caller gets what the reserves lose. -/
theorem no_arbitrage_of_product [OneCallAtATime p] [M : Model p] {A B : M.State → Address} {X Y : M.State → Nat} {I : M.State → Prop}
    (born : ∀ c b, M.Created c [] b → M.Valid b → I b)
    (always : ∀ a c m xs b, M.Step a c m xs b → M.Valid b → I a → I b)
    (books : ∀ G a c m xs b, M.Step a c m xs b → I a → c.self ∉ G → c.sender ∈ G → A b = A a ∧ B b = B a ∧
      moved G (A a) c (xs.map (·.request)) = X a - X b ∧ moved G (B a) c (xs.map (·.request)) = Y a - Y b)
    (product : ∀ a c m xs b, M.Step a c m xs b → I a → X a * Y a ≤ X b * Y b)
    (both : ∀ a, I a → (X a = 0 ↔ Y a = 0)) : Spec.NoArbitrage p [A,B] := by
  intro h n G alone kept
  have out := h.not_member G
  simp only [Life.gainAfter] at kept ⊢
  replace alone : ∀ c ∈ h.calls.drop n, c.by (h.outside G) := by simpa [Life.others] using alone
  generalize h.outside G = G at *
  obtain ⟨u,one,two⟩ := h.run.split n
  have start := h.birth
  have first := one.history start.1
  have iu : I (M.view u) := first.2.keeps (fun a c m xs b _ vb _ s => always a c m xs b s vb) (born _ _ start.2 first.2.first)
  have all : ∀ {cs : List Call} {s t : State}, Run p h.me s cs t → Valid p s → I (M.view s) → (∀ c ∈ cs, c.by G) →
      A (M.view t) = A (M.view s) ∧ B (M.view t) = B (M.view s) ∧ gain G (A (M.view s)) cs = X (M.view s) - X (M.view t) ∧
      gain G (B (M.view s)) cs = Y (M.view s) - Y (M.view t) ∧ X (M.view s) * Y (M.view s) ≤ X (M.view t) * Y (M.view t) := by
    intro cs s t run
    induction run with
    | nil => intros; simp [gain]
    | @cons s t c cs fits rest ih =>
      intro valid i by_
      have ⟨after,step⟩ := fits.step valid
      have ⟨a,b,x,y⟩ := books G _ _ _ _ _ step i (fits.self ▸ out) (by_ c (by simp))
      rw [Call.requests] at x y
      have ⟨a',b',x',y',l⟩ := ih after (always _ _ _ _ _ step (M.valid after) i) fun c m => by_ c (by simp [m])
      have := product _ _ _ _ _ step i
      rw [a] at x' a'; rw [b] at y' b'
      simp only [gain,List.map_cons,List.sum_cons,Call.gain] at *
      exact ⟨a',b',by omega,by omega,by omega⟩
  have ⟨a,b,x,y,l⟩ := all two first.1 iu alone
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at kept ⊢
  simp only [Life.now,a,b,x,y] at kept ⊢
  have e := both _ iu
  generalize X (M.view u) = x0 at *; generalize Y (M.view u) = y0 at *
  generalize X (M.view h.state) = x1 at *; generalize Y (M.view h.state) = y1 at *
  have hx : x1 ≤ x0 := by omega
  have hy : y1 ≤ y0 := by omega
  rcases Nat.eq_zero_or_pos x0 with z | px
  · have := e.mp z; omega
  have py : 0 < y0 := Nat.pos_of_ne_zero fun z => by have := e.mpr z; omega
  constructor
  · refine Int.sub_nonpos_of_le (Int.ofNat_le.mpr (Nat.le_of_not_lt fun less => ?_))
    have := Nat.mul_lt_mul_of_pos_right less py
    have := Nat.mul_le_mul_left x1 hy; omega
  · refine Int.sub_nonpos_of_le (Int.ofNat_le.mpr (Nat.le_of_not_lt fun less => ?_))
    have := Nat.mul_lt_mul_of_pos_left less px
    have := Nat.mul_le_mul_right y1 hx; omega

/-- A payout of at most the part `i/(x+i)` of a reserve does not lower the product. Rounding down helps the pool. -/
theorem product_kept {x y i n d : Nat} (part : n * (x+i) ≤ i * d) : x * y ≤ (x+i) * (y - n*y/d) := by
  rcases Nat.eq_zero_or_pos d with rfl | pos
  · simpa using Nat.mul_le_mul_right y (Nat.le_add_right x i)
  have low : (x+i) * (n*y/d) ≤ i*y := by
    refine Nat.le_of_mul_le_mul_right ?_ pos
    calc (x+i) * (n*y/d) * d = (x+i) * (n*y/d*d) := Nat.mul_assoc ..
      _ ≤ (x+i) * (n*y) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
      _ = n*(x+i)*y := by grind
      _ ≤ i*d*y := Nat.mul_le_mul_right _ part
      _ = i*y*d := by grind
  rw [Nat.mul_sub]
  have : (x+i)*y = x*y + i*y := Nat.add_mul ..
  omega
theorem product_kept' {x y i n d : Nat} (part : n * (y+i) ≤ i * d) : x * y ≤ (x - n*x/d) * (y+i) := by
  have := product_kept (y := x) part
  rwa [Nat.mul_comm y, Nat.mul_comm (y+i)] at this

end Hence.Core.Spec
