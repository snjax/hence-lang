import Hence.Core.Theory.Words

/-! Trades that keep something, such as the level of a curve, give no token away for nothing. `no_arbitrage_of` says it for any
number of tokens and knows no curve. The product of two reserves is one case, Hence/Core/Theory/Level.lean has others. -/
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

theorem Run.last {me : Nat} {s t : State} {cs : List Call} (h : Run p me s cs t) :
    ((cs.getLast?.map (·.result.state)).getD s) = t := by
  induction h with
  | nil => rfl
  | @cons s t c cs fits rest ih => cases cs with
    | nil => cases rest; rfl
    | cons d ds =>
      rw [List.getLast?_cons_cons]
      simp only [List.getLast?_eq_some_getLast (List.cons_ne_nil d ds), Option.map_some, Option.getD_some] at ih ⊢
      exact ih

/-- `T i` are the tokens and `R i` the reserves. `I` is always true of the contract, `kind` are the methods in question, and `S`
    holds when the group begins, and these methods keep it. `K a b` says that `b` is no worse for the contract than `a`.
    `books`: a caller gets at most what the reserves lose. `strict`: if no reserve has grown and `K` holds, none has fallen. -/
theorem no_arbitrage_of [OneCallAtATime p] [M : Model p] {ι : Type} {T : ι → M.State → Address} {R : ι → M.State → Nat}
    {I S : M.State → Prop} {K : M.State → M.State → Prop} {kind : String → Prop}
    (born : ∀ c b, M.Created c [] b → M.Valid b → I b)
    (always : ∀ a c m xs b, M.Step a c m xs b → M.Valid b → I a → I b)
    (stays : ∀ a c m xs b, M.Step a c m xs b → kind m → I a → S a → S b)
    (books : ∀ G a c m xs b, M.Step a c m xs b → kind m → I a → S a → c.self ∉ G → c.sender ∈ G → ∀ i,
      T i b = T i a ∧ moved G (T i a) c (xs.map (·.request)) ≤ R i a - R i b)
    (refl : ∀ a, K a a) (trans : ∀ a b d, I a → S a → K a b → K b d → K a d)
    (keeps : ∀ a c m xs b, M.Step a c m xs b → kind m → I a → S a → K a b)
    (strict : ∀ a b, I a → I b → S a → K a b → (∀ i, R i b ≤ R i a) → ∀ i, R i a ≤ R i b)
    (h : Life p) (n : Nat) (G : Group) (alone : h.others G n = []) (only : ∀ c ∈ h.entries n, kind c.method) (while_ : S (h.after n))
    (kept : ∀ i, 0 ≤ h.gainAfter n G (T i h.now)) : ∀ i, h.gainAfter n G (T i h.now) ≤ 0 := by
  have out := h.not_member G
  simp only [Life.gainAfter_alone] at kept ⊢
  replace alone : ∀ c ∈ h.calls.drop n, c.by (h.outside G) := by simpa [Life.others_alone] using alone
  replace only : ∀ c ∈ h.calls.drop n, kind c.method := by
    intro c m; exact only c.toEntered (h.entries_alone n ▸ List.mem_map_of_mem m)
  generalize h.outside G = G at *
  obtain ⟨u,one,two⟩ := h.run.split n
  simp only [Life.after, one.last] at while_
  have start := h.birth
  have first := one.history start.1
  have iu : I (M.view u) := first.2.keeps (fun a c m xs b _ vb _ s => always a c m xs b s vb) (born _ _ start.2 first.2.first)
  have all : ∀ {cs : List Call} {s t : State}, Run p h.me s cs t → Valid p s → I (M.view s) → S (M.view s) → (∀ c ∈ cs, c.by G) →
      (∀ c ∈ cs, kind c.method) → I (M.view t) ∧ K (M.view s) (M.view t) ∧ ∀ i, T i (M.view t) = T i (M.view s) ∧
        gainAlone G (T i (M.view s)) cs ≤ R i (M.view s) - R i (M.view t) := by
    intro cs s t run
    induction run with
    | nil => intro _ i _ _ _; exact ⟨i,refl _,fun i => ⟨rfl,by simp [gainAlone]⟩⟩
    | @cons s t c cs fits rest ih =>
      intro valid i w by_ only
      have ⟨after,step⟩ := fits.step valid
      have k := only c (by simp)
      have b := books G _ _ _ _ _ step k i w (fits.self ▸ out) (by_ c (by simp))
      rw [Call.requests] at b
      have ⟨j,l,b'⟩ := ih after (always _ _ _ _ _ step (M.valid after) i) (stays _ _ _ _ _ step k i w) (fun c m => by_ c (by simp [m]))
        fun c m => only c (by simp [m])
      refine ⟨j,trans _ _ _ i w (keeps _ _ _ _ _ step k i w) l,fun x => ?_⟩
      have ⟨a,g⟩ := b x
      have ⟨a',g'⟩ := b' x
      rw [a] at g' a'
      simp only [gainAlone,List.map_cons,List.sum_cons,Entered.gain] at *
      exact ⟨a',by omega⟩
  have ⟨j,l,b⟩ := all two first.1 iu while_ alone only
  have less : ∀ i, R i h.now ≤ R i (M.view u) := fun i => by
    have := kept i; have ⟨e,g⟩ := b i; simp only [Life.now,e] at *; omega
  intro i
  have := strict _ _ iu j while_ l less i
  have ⟨e,g⟩ := b i
  simp only [Life.now,e] at *; omega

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
  have := no_arbitrage_of (M := M) (ι := Bool) (T := fun i => cond i A B) (R := fun i => cond i X Y) (I := I) (S := fun _ => True)
    (K := fun a b => X a * Y a ≤ X b * Y b) (kind := fun _ => True) born always (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun G a c m xs b s _ i _ o m => by
      have ⟨x,y,z,w⟩ := books G a c _ xs b s i o m
      intro i; cases i
      · exact ⟨y,Int.le_of_eq w⟩
      · exact ⟨x,Int.le_of_eq z⟩)
    (fun _ => Nat.le_refl _) (fun _ _ _ _ _ => Nat.le_trans) (fun a c m xs b s _ i _ => product a c m xs b s i)
    (fun a b i _ _ l less => by
      have hx : X b ≤ X a := less true
      have hy : Y b ≤ Y a := less false
      have e := both _ i
      have : X a ≤ X b ∧ Y a ≤ Y b := by
        rcases Nat.eq_zero_or_pos (X a) with z | px
        · have := e.mp z; omega
        have py : 0 < Y a := Nat.pos_of_ne_zero fun z => by have := e.mpr z; omega
        constructor
        · refine Nat.le_of_not_lt fun less => ?_
          have := Nat.mul_lt_mul_of_pos_right less py
          have := Nat.mul_le_mul_left (X b) hy; omega
        · refine Nat.le_of_not_lt fun less => ?_
          have := Nat.mul_lt_mul_of_pos_left less px
          have := Nat.mul_le_mul_right (Y b) hx; omega
      intro i; cases i <;> simp [this])
    h n G alone (fun _ _ => trivial) trivial
    (fun i => by cases i <;> exact kept _ (by simp))
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact this true
  · exact this false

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
