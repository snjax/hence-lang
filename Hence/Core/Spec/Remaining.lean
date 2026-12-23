import Hence.Core.Spec.Replay

/-!
Conditions that can never be true do not belong in the list of a finished
contract. Its states are valid and every entry fits into one word. This gives
sharper bounds than the types alone, and it shows that an entry left open by a
transition can take the rest of a known sum.
-/
namespace Hence.Core.Spec
variable {p : Spec} {s t : State} {b : Caps}

/-- One storage word holds each entry whose keys have the declared types. -/
def Words (p : Spec) (s : State) : Prop := ∀ t ∈ p.tables, ∀ ks, keysFit t.keys ks → s t.name ks < 2^256

/-- The state of a deployed contract between two calls. -/
structure Stored (p : Spec) (s : State) : Prop where
  valid : Valid p s
  word : Words p s

/- ## Bounds -/

theorem Bounded.uncons {a : Option Nat} {us : List (Option Nat)} {k : Nat} {ks : List Nat}
    (h : Bounded (a :: us) (k :: ks)) : Below a k ∧ Bounded us ks :=
  ⟨h.2 0 a k rfl rfl,by simpa using h.1,fun i x v hx hv => h.2 (i+1) x v (by simpa using hx) (by simpa using hv)⟩

theorem Low.min {a b : Caps} (x : Low a s) (y : Low b s) : Low (a.min b) s := by
  intro t us ks known m hm
  have x := x t us ks known
  have y := y t us ks known
  simp only [Caps.min] at hm
  cases ea : a t us <;> cases eb : b t us <;> simp only [ea,eb,Option.some.injEq,reduceCtorEq] at hm
  · exact y m (hm ▸ eb)
  · exact x m (hm ▸ ea)
  · have := x _ ea; have := y _ eb; subst hm; exact Nat.lt_min.mpr ⟨by assumption,by assumption⟩

def Cap.True (s : State) (c : Cap) : Prop := ∀ ks, c.contains ks = true → s c.table ks < c.limit

private theorem box_covers : ∀ {box : List (Nat × Option Nat)} {us : List (Option Nat)} {ks : List Nat},
    box.length = us.length → ((box.zip us).all fun ((lo,hi),u) => lo == 0 && hi.all fun h => u.any (· ≤ h)) = true →
    Bounded us ks → box.length = ks.length ∧ ((box.zip ks).all fun ((lo,hi),k) => lo ≤ k && hi.all (k < ·)) = true
  | [], [], ks, _, _, known => ⟨by simpa using known.1,by simp⟩
  | (lo,hi) :: box, u :: us, [], _, _, known => by have := known.1; simp at this
  | (lo,hi) :: box, u :: us, k :: ks, len, h, known => by
    simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨below,known⟩ := known.uncons
    obtain ⟨l,rest⟩ := box_covers (by simpa using len) h.2 known
    refine ⟨by simp [l],?_⟩
    simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true,rest,and_true]
    refine ⟨by simp [h.1.1],?_⟩
    cases hi with
    | none => rfl
    | some n =>
      have := h.1.2
      cases u with
      | none => simp at this
      | some m => have := below m rfl; simp at *; omega

theorem Cap.covers_contains {c : Cap} {us : List (Option Nat)} {ks : List Nat} (h : c.covers us = true)
    (known : Bounded us ks) : c.contains ks = true := by
  unfold Cap.covers at h
  unfold Cap.contains
  cases e : c.box with
  | none => rfl
  | some box =>
    simp only [e,Option.all_some,Bool.and_eq_true,beq_iff_eq] at h ⊢
    exact box_covers h.1 h.2 known

private theorem least_mem : ∀ {ns : List Nat} {n : Nat}, least ns = some n → n ∈ ns
  | a :: ns, n, h => by
    simp only [least,Option.some.injEq] at h
    cases e : least ns with
    | none => rw [e] at h; exact h ▸ List.mem_cons_self
    | some m =>
      rw [e] at h
      have h : min a m = n := h
      have := least_mem e
      by_cases l : a ≤ m
      · rw [Nat.min_eq_left l] at h; exact h ▸ List.mem_cons_self
      · rw [Nat.min_eq_right (by omega)] at h; exact h ▸ List.mem_cons_of_mem _ this

private theorem mem_tuples : ∀ {us : List (Option Nat)} {all : List (List Nat)} {ks : List Nat},
    tuples us = some all → Bounded us ks → ks ∈ all
  | [], all, ks, h, known => by
    cases h
    have := known.1
    simp at this; simp [List.eq_nil_of_length_eq_zero this.symm]
  | none :: us, all, ks, h, known => by cases h
  | some u :: us, all, [], h, known => by have := known.1; simp at this
  | some u :: us, all, k :: ks, h, known => by
    obtain ⟨below,known⟩ := known.uncons
    simp only [tuples] at h
    cases e : tuples us with
    | none => simp [e] at h
    | some rest =>
      simp only [e,Option.bind_eq_bind,Option.bind_some] at h
      split at h
      · cases h
      · cases h
        exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (below u rfl),List.mem_map.mpr ⟨ks,mem_tuples e known,rfl⟩⟩

private theorem mapM_mem {α β} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], _, _, _, m => by cases m
  | a :: xs, ys, h, x, m => by
    rw [List.mapM_cons] at h
    cases ea : f a with
    | none => simp [ea] at h
    | some z => cases es : xs.mapM f with
      | none => simp [ea,es] at h
      | some zs =>
        simp [ea,es] at h
        subst h
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨z,List.mem_cons_self,ea⟩
        · obtain ⟨y,hy,e⟩ := mapM_mem es x m
          exact ⟨y,List.mem_cons_of_mem _ hy,e⟩

private theorem le_foldl_max : ∀ (ns : List Nat) (a : Nat), a ≤ ns.foldl max a ∧ ∀ n ∈ ns, n ≤ ns.foldl max a
  | [], a => ⟨Nat.le_refl a,by simp⟩
  | n :: ns, a => by
    obtain ⟨x,y⟩ := le_foldl_max ns (max a n)
    refine ⟨Nat.le_trans (Nat.le_max_left a n) x,fun m hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Nat.le_trans (Nat.le_max_right a m) x
    · exact y m hm

theorem Low.of {cs : List Cap} (h : ∀ c ∈ cs, c.True s) : Low (.of cs) s := by
  intro t us ks known m hm
  have use : ∀ (q : Cap → Bool) n, least (((cs.filter (·.table == t)).filter q).map (·.limit)) = some n →
      (∀ c, q c = true → c.contains ks = true) → s t ks < n := by
    intro q n e all
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (least_mem e)
    obtain ⟨hc,hq⟩ := List.mem_filter.mp hc
    obtain ⟨hc,ht⟩ := List.mem_filter.mp hc
    exact beq_iff_eq.mp ht ▸ h c hc ks (all c hq)
  simp only [Caps.of] at hm
  split at hm
  · next n e => cases hm; exact use _ _ e fun c hc => Cap.covers_contains hc known
  · cases et : tuples us with
    | none => simp [et] at hm
    | some all =>
      simp only [et,Option.bind_eq_bind,Option.bind_some] at hm
      cases em : all.mapM fun ks => least (((cs.filter (·.table == t)).filter (·.contains ks)).map (·.limit)) with
      | none => rw [em] at hm; cases hm
      | some ns =>
        rw [em] at hm
        simp only [Option.bind_some,Option.pure_def,Option.some.injEq] at hm
        obtain ⟨n,hn,e⟩ := mapM_mem em ks (mem_tuples et known)
        exact hm ▸ Nat.lt_of_lt_of_le (use _ _ e fun _ => id) ((le_foldl_max ns 0).2 n hn)

private theorem keysFit_of : ∀ {tys : List Ty} {at' : List Nat}, tys.length = at'.length →
    (((tys.map fun t => (0,t.bound)).zip at').all fun ((lo,hi),k) => lo ≤ k && hi.all (k < ·)) = true → keysFit tys at'
  | [], [], _, _ => trivial
  | t :: tys, a :: at', len, h => by
    simp only [List.map_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at h
    exact ⟨h.1.2,keysFit_of (by simpa using len) h.2⟩

theorem Low.words (typed : Typed p.tables s) (word : Words p s) : Low (.words p) s := by
  refine .min (.declared typed) (.of fun c hc ks inside => ?_)
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
  simp only [Cap.contains,Option.all_some,Bool.and_eq_true,beq_iff_eq] at inside
  exact word t ht ks (keysFit_of (by simpa using inside.1) inside.2)

/- ### What the invariants say about single entries -/

private theorem parts_le {env : List Nat} : ∀ (x : Expr) (n v : Nat), x.eval s nobody env = some v → v ≤ n →
    ∀ q ∈ x.parts n, ∃ vs, evalAll s nobody env q.2.1 = some vs ∧ s q.1 vs ≤ q.2.2
  | x, n, v, ev, le, q, hq => by
    unfold Expr.parts at hq
    split at hq
    · next t ks =>
      cases List.mem_singleton.mp hq
      simp only [Expr.eval] at ev
      cases ek : evalAll s nobody env ks with
      | none => simp [ek] at ev
      | some vs => simp [ek] at ev; exact ⟨vs,rfl,ev ▸ le⟩
    · next x y =>
      simp only [Expr.eval] at ev
      cases ex : x.eval s nobody env with
      | none => simp [ex] at ev
      | some a => cases ey : y.eval s nobody env with
        | none => simp [ex,ey] at ev
        | some b =>
          simp [ex,ey,Op.apply] at ev
          rcases List.mem_append.mp hq with hq | hq
          · exact parts_le x n a ex (by omega) q hq
          · exact parts_le y n b ey (by omega) q hq
    · next x k =>
      split at hq
      · cases hq
      · next pos =>
        simp only [Expr.eval] at ev
        cases ex : x.eval s nobody env with
        | none => simp [ex] at ev
        | some a =>
          simp [ex,Op.apply] at ev
          exact parts_le x (n/k) a ex ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega)) q hq
    · next k x _ =>
      split at hq
      · cases hq
      · next pos =>
        simp only [Expr.eval] at ev
        cases ex : x.eval s nobody env with
        | none => simp [ex] at ev
        | some a =>
          simp [ex,Op.apply] at ev
          exact parts_le x (n/k) a ex ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)) q hq
    · cases hq

private theorem caps_true {box : List Expr → Option (List (Nat × Option Nat))} {e : Expr}
    (h : ∀ ks b, box ks = some b → ∀ at', (Cap.mk "" (some b) 0).contains at' = true →
      ∃ env, e.True s nobody env ∧ ∀ vs, evalAll s nobody env ks = some vs → vs = at') :
    ∀ c ∈ e.caps box, c.True s := by
  intro cap hcap
  have rows : ∀ (x : Expr) n, (∀ env, e.True s nobody env → ∃ v, x.eval s nobody env = some v ∧ v ≤ n) →
      cap ∈ Expr.caps.rows box (x.parts n) → cap.True s := by
    intro x n le mem at' inside
    obtain ⟨⟨t,ks,m⟩,hq,e⟩ := List.mem_filterMap.mp mem
    cases eb : box ks with
    | none => simp [eb] at e
    | some b =>
      simp only [eb,Option.map_some,Option.some.injEq] at e
      subst e
      obtain ⟨env,ok,uniq⟩ := h ks b eb at' inside
      obtain ⟨v,ev,le⟩ := le env ok
      obtain ⟨vs,ek,small⟩ := parts_le x n v ev le _ hq
      exact uniq vs ek ▸ Nat.lt_succ_of_le small
  obtain ⟨q,hq,hcap⟩ := List.mem_flatMap.mp hcap
  have fact : ∀ env, e.True s nobody env → Truth {state := s, env} nobody q.1 q.2 := fun env ok =>
    truth_facts {state := s, env} nobody e true ⟨1,ok,by simp⟩ q hq
  split at hcap
  · next x n =>
    refine rows x n (fun env ok => ?_) hcap
    obtain ⟨w,hw,z⟩ := fact env ok
    simp only [Frame.eval,Expr.eval] at hw
    cases ex : x.eval s nobody env with
    | none => simp [ex] at hw
    | some v =>
      simp only [ex,Option.bind_eq_bind,Option.bind_some,Op.apply,Option.some.injEq] at hw
      refine ⟨v,rfl,Classical.byContradiction fun no => ?_⟩
      rw [ite_eq_right no] at hw
      exact z.mpr rfl hw.symm
  · next x n =>
    refine rows x n (fun env ok => ?_) hcap
    obtain ⟨w,hw,z⟩ := fact env ok
    simp only [Frame.eval,Expr.eval] at hw
    cases ex : x.eval s nobody env with
    | none => simp [ex] at hw
    | some v =>
      simp only [ex,Option.bind_eq_bind,Option.bind_some,Op.apply,Option.some.injEq] at hw
      refine ⟨v,rfl,Classical.byContradiction fun no => ?_⟩
      rw [ite_eq_right (by omega)] at hw
      exact z.mpr rfl hw.symm
  · cases hcap

private theorem single_eval {env : List Nat} : ∀ {ks : List Expr} {box : List (Nat × Option Nat)}, single ks = some box →
    ∀ {at' vs : List Nat}, box.length = at'.length →
    ((box.zip at').all fun ((lo,hi),k) => lo ≤ k && hi.all (k < ·)) = true →
    evalAll s nobody env ks = some vs → vs = at'
  | [], box, h, at', vs, len, _, ev => by
    cases h
    simp only [evalAll] at ev
    cases ev
    exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | k :: ks, box, h, at', vs, len, inside, ev => by
    cases k <;> simp only [single,reduceCtorEq,Option.map_eq_some_iff] at h
    next n =>
    obtain ⟨rest,e,rfl⟩ := h
    cases at' with
    | nil => simp at len
    | cons a at' =>
      simp only [evalAll,Expr.eval] at ev
      cases er : evalAll s nobody env ks with
      | none => simp [er] at ev
      | some us =>
        simp [er] at ev
        subst ev
        simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true,decide_eq_true_eq,Option.all_some] at inside
        rw [single_eval (ks := ks) e (by simpa using len) inside.2 er]
        congr 1
        omega

private theorem whole_eval {tys : List Ty} {at' : List Nat} (len : tys.length = at'.length) {vs : List Nat}
    (h : evalAll s nobody at' ((List.range tys.length).map .var) = some vs) : vs = at' := by
  have go : ∀ (ns vs : List Nat), (∀ i ∈ ns, i < at'.length) →
      evalAll s nobody at' (ns.map .var) = some vs → vs = ns.map (at'[·]!) := by
    intro ns
    induction ns with
    | nil => intro vs _ h; simp only [List.map_nil,evalAll] at h; cases h; rfl
    | cons i ns ih =>
      intro vs lt h
      simp only [List.map_cons,evalAll,Expr.eval] at h
      have li := lt i List.mem_cons_self
      rw [List.getElem?_eq_getElem li] at h
      cases e : evalAll s nobody at' (ns.map .var) with
      | none => simp [e] at h
      | some us =>
        simp [e] at h
        rw [← h,ih us (fun j hj => lt j (List.mem_cons_of_mem _ hj)) e]
        simp [li]
  rw [go _ vs (by simp [len]) h,len]
  exact List.ext_getElem (by simp) fun i a b => by simp [b]

theorem Rule.caps_true {r : Rule} (h : r.Holds s) : ∀ c ∈ r.caps, c.True s := by
  cases r with
  | holds e =>
    refine Spec.caps_true fun ks box hb at' inside => ⟨[],h,fun vs ev => ?_⟩
    simp only [Cap.contains,Option.all_some,Bool.and_eq_true,beq_iff_eq] at inside
    exact single_eval hb inside.1 inside.2 ev
  | every tys e =>
    refine Spec.caps_true fun ks box hb at' inside => ?_
    simp only [Cap.contains,Option.all_some,Bool.and_eq_true,beq_iff_eq] at inside
    unfold whole at hb
    split at hb
    · next same =>
      cases hb
      have len : tys.length = at'.length := by simpa using inside.1
      exact ⟨at',h at' (keysFit_of len inside.2),fun vs ev => whole_eval len (beq_iff_eq.mp same ▸ ev)⟩
    · cases hb
  | sum | grows => intro c hc; cases hc

private theorem mem_le_sum {α} (f : α → Nat) {x : α} : ∀ {xs : List α}, x ∈ xs → f x ≤ (xs.map f).sum
  | a :: xs, h => by
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := mem_le_sum f h; omega

theorem Total.entry {T : String} {n : Nat} (h : Total s T n) (ks : List Nat) : s T ks ≤ n := by
  obtain ⟨u,cover,sum⟩ := h
  by_cases z : s T ks = 0
  · omega
  · have := sum _ (nodup_distinct u) fun x hx => mem_distinct.mpr hx
    rw [← this]
    exact mem_le_sum _ (mem_distinct.mpr (cover ks z))

private theorem nobody_real : nobody.Real := by constructor <;> decide

theorem Rule.sums_true {r : Rule} (low : Low b s) (h : r.Holds s) : ∀ c ∈ r.sums b, c.True s := by
  cases r with
  | sum t total =>
    intro c hc ks _
    obtain ⟨n,ev,sum⟩ := h
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hc
    have := upper_sound nobody_real low .nil total n ev m (by simpa using hm)
    have := sum.entry ks
    exact Nat.lt_of_le_of_lt this ‹_›
  | holds | every | grows => intro c hc; cases hc

theorem Low.stored (h : Stored p s) : Low (.stored p) s := by
  have first : Low ((Caps.words p).min (.of (p.invariants.flatMap (·.rule.caps)))) s := by
    refine .min (.words h.valid.1 h.word) (.of fun c hc => ?_)
    obtain ⟨i,hi,hc⟩ := List.mem_flatMap.mp hc
    exact Rule.caps_true (h.valid.2 i hi) c hc
  refine .min first (.of fun c hc => ?_)
  obtain ⟨i,hi,hc⟩ := List.mem_flatMap.mp hc
  exact Rule.sums_true first (h.valid.2 i hi) c hc

/- ## Open values -/

mutual
private theorem reads_eval (c : Ctx) (env : List Nat) : ∀ (e : Expr), (∀ T, e.reads T = true → s T = t T) →
    e.eval s c env = e.eval t c env
  | .lit _, _ | .var _, _ | .ctx _, _ => rfl
  | .read T keys, h => by
    simp only [Expr.reads,Bool.or_eq_true] at h
    rw [Expr.eval,Expr.eval,readsAny_eval c env keys fun T' h' => h T' (.inr h'),h T (.inl (by simp))]
  | .op _ x y, h => by
    simp only [Expr.reads,Bool.or_eq_true] at h
    rw [Expr.eval,Expr.eval,reads_eval c env x fun T h' => h T (.inl h'),reads_eval c env y fun T h' => h T (.inr h')]
  | .ite x y z, h => by
    simp only [Expr.reads,Bool.or_eq_true] at h
    rw [Expr.eval,Expr.eval,reads_eval c env x fun T h' => h T (.inl (.inl h')),
      reads_eval c env y fun T h' => h T (.inl (.inr h')),reads_eval c env z fun T h' => h T (.inr h')]
private theorem readsAny_eval (c : Ctx) (env : List Nat) : ∀ (es : List Expr), (∀ T, readsAny T es = true → s T = t T) →
    evalAll s c env es = evalAll t c env es
  | [], _ => rfl
  | e :: es, h => by
    simp only [readsAny,Bool.or_eq_true] at h
    rw [evalAll,evalAll,reads_eval c env e fun T h' => h T (.inl h'),readsAny_eval c env es fun T h' => h T (.inr h')]
end

/-- The open entry `k` takes whatever the smaller entries `g` leave of the sum. -/
private theorem sum_refill {f g : List Nat → Nat} {n : Nat} {u : List (List Nat)} (k : List Nat)
    (cover : ∀ x, f x ≠ 0 → x ∈ u) (sum : ∀ ks : List (List Nat), ks.Nodup → u ⊆ ks → (ks.map f).sum = n)
    (less : ∀ x, g x ≤ f x) (zero : g k = 0) : ∃ v ≤ n,
    let h := fun x => if x = k then v else g x
    (∀ x, h x ≠ 0 → x ∈ u ++ [k]) ∧ ∀ ks : List (List Nat), ks.Nodup → u ++ [k] ⊆ ks → (ks.map h).sum = n := by
  let S := distinct (u ++ [k])
  have whole : (S.map f).sum = n := sum S (nodup_distinct _) fun x hx => mem_distinct.mpr (List.mem_append_left _ hx)
  have below : ∀ xs : List (List Nat), (xs.map g).sum ≤ (xs.map f).sum := by
    intro xs
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih => simp only [List.map_cons,List.sum_cons]; exact Nat.add_le_add (less x) ih
  have small := whole ▸ below S
  refine ⟨n - (S.map g).sum,Nat.sub_le _ _,fun x hx => ?_,fun ks nd sub => ?_⟩
  · by_cases e : x = k
    · simp [e]
    · refine List.mem_append_left _ (cover x fun z => hx ?_)
      have := less x
      simp only [e,ite_false]; omega
  · rw [sum_differ (g := g) (k := k) (fun x hx => by simp [hx]) zero nd (sub (by simp)),
      sum_cover (small := S) (nodup_distinct _) nd (fun x hx => sub (mem_distinct.mp hx)) fun x hx => ?_]
    · simp only [ite_true]; omega
    · have : f x = 0 := Classical.byContradiction fun z =>
        hx (mem_distinct.mpr (List.mem_append_left _ (cover x z)))
      have := less x
      omega

private theorem deltas_none {us : List Update} {T : String} (h : ∀ u ∈ us, u.table ≠ T) (ks : List Nat) : deltas us T ks = [] := by
  simp only [deltas,List.map_eq_nil_iff,List.filter_eq_nil_iff]
  intro u hu
  simp [h u hu]

private theorem only_debits {ds : List Delta} (h : ∀ d ∈ ds, (∃ n, d = .sub n) ∨ ∃ k, d = .solve k) (v : Nat) :
    credits ds = 0 ∧ result ds v = v - debits ds := by
  have a : assigned ds = [] := by
    simp only [assigned,List.filterMap_eq_nil_iff]
    intro d hd
    rcases h d hd with ⟨n,rfl⟩ | ⟨k,rfl⟩ <;> rfl
  have b : credits ds = 0 := by
    refine sum_zero fun d hd => ?_
    rcases h d hd with ⟨n,rfl⟩ | ⟨k,rfl⟩ <;> rfl
  exact ⟨b,by simp [result,a,b]⟩

private theorem restores_kind {T table : String} {d : Delta} : restores p T table d.kind = restores p T table d := by
  cases d <;> rfl

/-- If only a covered part of a known sum moves, the open entry has a value that
    restores every invariant. -/
theorem restored {T : String} {us : List Update} (low : Low b s) (valid : Valid p s)
    (mild : ∀ u ∈ us, restores p T u.table u.delta = true) (open_ : ∃ u ∈ us, ∃ k, u.delta = .solve k)
    (paid : ∀ u ∈ us, funded (deltas us u.table u.keys) (s u.table u.keys) = true)
    (fits : ∃ i ∈ p.invariants, ∃ total, i.rule = .sum T total ∧
      ∀ r ∈ p.tables, r.name = T → ∀ n, r.value.bound = some n → total.exceeds b [] n = false)
    (still : ∀ i ∈ p.invariants, ∀ x y, i.rule ≠ .grows x y) : ∃ t, Solution p false us s t := by
  obtain ⟨i,hi,total,rule,room⟩ := fits
  have holds := valid.2 i hi
  rw [rule] at holds
  obtain ⟨n,value,support,cover,sum⟩ := holds
  have known : Total s T n := ⟨support,cover,sum⟩
  obtain ⟨o,ho,k,ok⟩ := open_
  have unread : ∀ u ∈ us, ∀ i ∈ p.invariants, i.rule.reads u.table = false := fun u hu i hi => by
    have := mild u hu
    simp only [restores,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false] at this
    simpa using this.1 i hi
  have here : o.table = T := by have := mild o ho; simp [restores,ok] at this; exact this.2
  -- On `T` there are only debits and open entries.
  have debits_ : ∀ ks, ∀ d ∈ deltas us T ks, (∃ n, d = .sub n) ∨ ∃ k, d = .solve k := by
    intro ks d hd
    obtain ⟨u,hu,ht,_,rfl⟩ := mem_deltas.mp hd
    have := mild u hu
    have summed : (p.invariants.any (·.rule.sums? u.table)) = true :=
      List.any_eq_true.mpr ⟨i,hi,by rw [rule,ht]; simp [Rule.sums?]⟩
    cases e : u.delta with
    | sub n => exact .inl ⟨n,rfl⟩
    | solve k => exact .inr ⟨k,rfl⟩
    | set n | add n => simp [restores,e,summed] at this
  have covered : ∀ ks, debits (deltas us T ks) ≤ s T ks := by
    intro ks
    cases e : deltas us T ks with
    | nil => exact Nat.zero_le _
    | cons d ds =>
      obtain ⟨u,hu,ht,hk,_⟩ := mem_deltas.mp (e ▸ List.mem_cons_self : d ∈ deltas us T ks)
      have := paid u hu
      rw [ht,hk,e] at this
      exact of_decide_eq_true this
  let g := fun ks => if solved (deltas us T ks) then 0 else s T ks - debits (deltas us T ks)
  have here' : solved (deltas us T o.keys) = true :=
    List.any_eq_true.mpr ⟨_,mem_deltas.mpr ⟨o,ho,here,rfl,rfl⟩,by rw [ok]⟩
  obtain ⟨v,small,support',sum'⟩ := sum_refill (g := g) o.keys cover sum
    (fun x => by simp only [g]; split <;> omega) (by simp [g,here'])
  let final : State := fun tb ks => if tb = T then (if ks = o.keys then v else g ks) else s.update us tb ks
  have onT : ∀ ks, final T ks = if ks = o.keys then v else g ks := fun ks => by simp [final]
  have same : ∀ tb, (∀ u ∈ us, u.table ≠ tb) → s tb = final tb := by
    intro tb h
    have : tb ≠ T := fun e => h o ho (here.trans e.symm)
    funext ks
    simp [final,this,State.update,deltas_none h,result,assigned,debits,credits]
  have reads : ∀ i ∈ p.invariants, ∀ tb, i.rule.reads tb = true → s tb = final tb := fun i hi tb h =>
    same tb fun u hu e => by have := unread u hu i hi; rw [e,h] at this; cases this
  refine ⟨final,?_,⟨?_,?_⟩,.inr ?_⟩
  · intro tb ks
    dsimp only
    by_cases e : tb = T
    · subst e
      split
      · rw [(only_debits (debits_ ks) 0).1]; exact Nat.zero_le _
      · next no =>
        have : ks ≠ o.keys := fun e => no (e ▸ here')
        rw [onT,(only_debits (debits_ ks) _).2]
        simp [this,g,no]
    · split
      · next yes =>
        obtain ⟨d,hd,sd⟩ := List.any_eq_true.mp yes
        obtain ⟨u,hu,ht,_,rfl⟩ := mem_deltas.mp hd
        have := mild u hu
        cases ed : u.delta <;> simp [ed] at sd
        simp [restores,ed] at this
        exact absurd (ht.symm.trans this.2) e
      · simp [final,e,State.update]
  · intro row hrow ks
    refine (Ty.has_iff _ _).mpr fun m hm => ?_
    have before := (Ty.has_iff _ _).mp (valid.1 row hrow ks) m hm
    by_cases e : row.name = T
    · have limit : n < m := by
        have := room row hrow e m hm
        unfold Expr.exceeds at this
        split at this
        · cases this
        · next a ha =>
          have up := upper_sound nobody_real low .nil total n value a ha
          have : a ≤ m := by simpa using this
          omega
      have := known.entry ks
      rw [e,onT]
      split
      · omega
      · simp only [g]; split <;> omega
    · have : final row.name ks = s.update us row.name ks := by simp [final,e]
      rw [this,State.update]
      by_cases touched : ∃ u ∈ us, u.table = row.name
      · rw [(only_debits (fun d hd => ?_) _).2]
        · omega
        · obtain ⟨u,hu,ht,_,rfl⟩ := mem_deltas.mp hd
          have := mild u hu
          have finite : (p.tables.filter (·.name == u.table)).all (·.value.bound.isNone) = false := by
            simp only [List.all_eq_false]
            exact ⟨row,List.mem_filter.mpr ⟨hrow,by simp [ht]⟩,by simp [hm]⟩
          cases ed : u.delta with
          | sub n => exact .inl ⟨n,rfl⟩
          | solve k => exact .inr ⟨k,rfl⟩
          | set n | add n => simp [restores,ed,finite] at this
      · rw [deltas_none fun u hu e => touched ⟨u,hu,e⟩]
        simpa [result,assigned,debits,credits] using before
  · intro j hj
    have old := valid.2 j hj
    have reads := reads j hj
    cases er : j.rule with
    | holds e =>
      rw [er] at old reads
      exact (reads_eval nobody [] e reads).symm.trans old
    | every tys e =>
      rw [er] at old reads
      exact fun ks fit => (reads_eval nobody ks e reads).symm.trans (old ks fit)
    | grows => trivial
    | sum tb total' =>
      rw [er] at old reads
      obtain ⟨m,ev,tot⟩ := old
      refine ⟨m,(reads_eval nobody [] total' reads).symm.trans ev,?_⟩
      by_cases e : tb = T
      · subst e
        cases tot.unique known
        have : final tb = fun ks => if ks = o.keys then v else g ks := funext onT
        exact ⟨_,this ▸ support',this ▸ sum'⟩
      · have : s tb = final tb := same tb fun u hu ht => by
          have := mild u hu
          have summed : (p.invariants.any (·.rule.sums? u.table)) = true :=
            List.any_eq_true.mpr ⟨j,hj,by rw [er,ht]; simp [Rule.sums?]⟩
          have other : u.table ≠ T := fun x => e (ht.symm.trans x)
          cases ed : u.delta <;> simp [restores,ed,summed,other] at this
        obtain ⟨u,c,q⟩ := tot
        exact ⟨u,this ▸ c,this ▸ q⟩
  · intro j hj
    cases er : j.rule with
    | grows x y => exact absurd er (still j hj x y)
    | _ => trivial

/- ## The shorter list -/

private theorem balances_sound {body : Body} {T : String} (h : body.balances p b = some T) :
    (∀ w ∈ body.writes, restores p T w.1 w.2 = true) ∧
    (∃ i ∈ p.invariants, ∃ total, i.rule = .sum T total ∧
      ∀ r ∈ p.tables, r.name = T → ∀ n, r.value.bound = some n → total.exceeds b [] n = false) ∧
    ∀ i ∈ p.invariants, ∀ x y, i.rule ≠ .grows x y := by
  unfold Body.balances at h
  obtain ⟨T',_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · next all =>
    cases h
    simp only [Bool.and_eq_true] at all
    obtain ⟨⟨fits,still⟩,writes⟩ := all
    refine ⟨List.all_eq_true.mp writes,?_,fun i hi x y e => ?_⟩
    · obtain ⟨i,hi,ok⟩ := List.any_eq_true.mp fits
      split at ok
      · next t total rule =>
        simp only [Bool.and_eq_true,beq_iff_eq] at ok
        obtain ⟨rfl,ok⟩ := ok
        refine ⟨i,hi,total,rule,fun r hr name n hn => ?_⟩
        have := List.all_eq_true.mp ok r (List.mem_filter.mpr ⟨hr,by simp [name]⟩)
        simpa [hn] using this
      · cases ok
    · have := List.all_eq_true.mp still i hi
      simp [e] at this
  · cases h

theorem Limits.stored_knows (m : Method) : p.Knows false (.stored p m) (Stored p) m := by
  cases e : m.body.balances p (.stored p) with
  | none =>
    refine ⟨fun _ => True,⟨fun h => h.valid.1,.stored,fun yes => ?_⟩,fun _ _ _ _ _ => trivial⟩
    simp [Limits.stored,e] at yes
  | some T =>
    obtain ⟨writes,fits,still⟩ := balances_sound e
    refine ⟨fun u => restores p T u.table u.delta = true,⟨fun h => h.valid.1,.stored,fun _ _ _ good mild open_ calm => ?_⟩,
      fun w hw keys d kind => ?_⟩
    · exact restored (.stored good) good.valid mild open_ (fun u hu => (calm u hu).2) fits still
    · show restores p T w.1 d = true
      rw [← restores_kind,kind]; exact writes w hw

/-- The state of a contract whose constructor has not finished. -/
structure Fresh (p : Spec) (s : State) : Prop where
  typed : Typed p.tables s
  word : Words p s

theorem Limits.words_knows (m : Method) : p.Knows true ⟨.words p,false⟩ (Fresh p) m :=
  ⟨fun _ => True,⟨Fresh.typed,fun h => .words h.typed h.word,nofun⟩,fun _ _ _ _ _ => trivial⟩

end Hence.Core.Spec

namespace Hence.Core
open Spec
variable {p : Core.Spec} {c : Ctx} {why : Failure}

/-- The shorter list explains every failure of a call to a deployed contract. -/
theorem Spec.enter_remaining (formed : p.formed = true) (real : c.Real) {s : State} (stored : Stored p s)
    {i : Input} (h : (p.enter s c i).CanFailIn (Stored p) why) :
    p.Unknown i ∨ ∃ title m args, Listed p (Stored p) p.remaining title m false s c args why :=
  enter_table formed Limits.stored_knows real stored h

/-- The shorter list explains every failure of the constructor. -/
theorem Spec.create_remaining (formed : p.formed = true) (real : c.Real) {args : List Nat}
    (h : (p.create c args).CanFailIn (Fresh p) why) :
    Listed p (Fresh p) p.remaining "constructor" p.creation true State.empty c args why :=
  create_table formed (Limits.words_knows _) real ⟨start_typed formed,fun _ _ _ _ => Nat.two_pow_pos 256⟩ h

end Hence.Core
