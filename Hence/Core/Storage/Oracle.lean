import Hence.Core.Storage.Risk

/-! Collisions of a uniformly random hash against an adaptive adversary.

A `Game` is everybody who hashes: the adversary offline, every transaction,
every contract. Each question may depend on all previous answers. The hash is
sampled uniformly on a finite list of byte strings containing every question
the game can ask, so all probabilities are finite counts. A randomized
adversary is a distribution over games and obeys the same bound. -/
namespace Hence.Core.Storage
open EVM (Bytes Hash modulus)

inductive Game (α : Type u) where
  | done (a : α)
  | ask (p : Bytes) (next : Nat → Game α)

namespace Game
variable {α : Type u} {β : Type v}

def eval (H : Hash) : Game α → α
  | done a => a
  | ask p next => (next (H.word p)).eval H

/-- Every question of a run, in order and with repetitions. -/
def asked (H : Hash) : Game α → List Bytes
  | done _ => []
  | ask p next => p :: (next (H.word p)).asked H

def bind : Game α → (α → Game β) → Game β
  | done a, f => f a
  | ask p next, f => ask p fun v => (next v).bind f

instance : Monad Game where
  pure := done
  bind := bind

theorem eval_bind (H : Hash) (g : Game α) (f : α → Game β) :
    (g.bind f).eval H = (f (g.eval H)).eval H := by
  induction g with
  | done => rfl
  | ask p next ih => exact ih _

theorem asked_bind (H : Hash) (g : Game α) (f : α → Game β) :
    (g.bind f).asked H = g.asked H ++ (f (g.eval H)).asked H := by
  induction g with
  | done => rfl
  | ask p next ih => simp only [bind,asked,eval,ih,List.cons_append]

/-- Finitely many questions suffice for all answers of all hashes. -/
def domain : Game α → List Bytes
  | done _ => []
  | ask p next => p :: (List.range modulus).flatMap fun v => (next v).domain

theorem asked_domain (H : Hash) (g : Game α) : ∀ p ∈ g.asked H, p ∈ g.domain := by
  induction g with
  | done => intro p h; cases h
  | ask q next ih =>
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨_,List.mem_range.mpr (H.lt q),ih _ p h⟩)

end Game

/-- Change the hash of one byte string. -/
@[instance_reducible] def set (H : Hash) (p : Bytes) (v : Nat) : Hash where
  word q := if q = p then v % modulus else H.word q
  lt q := by
    split
    · exact Nat.mod_lt _ (by decide)
    · exact H.lt q

theorem set_word (H : Hash) (p q : Bytes) (v : Nat) :
    (set H p v).word q = if q = p then v % modulus else H.word q := rfl

def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sum n f + f n

open Classical in
/-- How many functions from `domain` to words satisfy `X`. Outside `domain`
    the hash agrees with `H`. -/
noncomputable def count (X : Hash → Prop) : List Bytes → Hash → Nat
  | [], H => if X H then 1 else 0
  | p::domain, H => sum modulus fun v => count X domain (set H p v)

/-- The probability of `X` for a hash that is uniform on `domain`. -/
noncomputable def Pr (domain : List Bytes) (H : Hash) (X : Hash → Prop) : Rat :=
  count X domain H / (modulus ^ domain.length : Nat)

theorem sum_mono {n : Nat} {f g : Nat → Nat} (h : ∀ v < n, f v ≤ g v) : sum n f ≤ sum n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih fun v hv => h v (by omega)) (h n (by omega))

theorem sum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ v < n, f v = g v) : sum n f = sum n g :=
  Nat.le_antisymm (sum_mono fun v hv => Nat.le_of_eq (h v hv))
    (sum_mono fun v hv => Nat.le_of_eq (h v hv).symm)

theorem sum_add (n : Nat) (f g : Nat → Nat) : sum n (fun v => f v + g v) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih]; omega

theorem sum_const (n c : Nat) : sum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih,Nat.succ_mul]

theorem sum_mul (n c : Nat) (f : Nat → Nat) : sum n (fun v => c * f v) = c * sum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih,Nat.mul_add]

theorem sum_swap (n m : Nat) (f : Nat → Nat → Nat) :
    sum n (fun a => sum m fun b => f a b) = sum m fun b => sum n fun a => f a b := by
  induction n with
  | zero => exact (sum_const m 0).symm
  | succ n ih => simp only [sum,ih,sum_add]

theorem Hash.ext {H K : Hash} (h : ∀ p, H.word p = K.word p) : H = K := by
  cases H; cases K; congr; funext p; exact h p

theorem set_comm (H : Hash) {p q : Bytes} (ne : p ≠ q) (u v : Nat) :
    set (set H p u) q v = set (set H q v) p u := by
  apply Hash.ext
  intro r
  simp only [set_word]
  by_cases rp : r = p <;> by_cases rq : r = q <;> simp_all

/-- `K` is a possible outcome of sampling `domain` on top of `H`. -/
def Off (domain : List Bytes) (H K : Hash) : Prop := ∀ p, p ∉ domain → K.word p = H.word p

theorem Off.refl (domain : List Bytes) (H : Hash) : Off domain H H := fun _ _ => rfl

theorem Off.set {domain : List Bytes} {H K : Hash} {p : Bytes} {v : Nat} (mem : p ∈ domain)
    (h : Off (domain.erase p) (set H p v) K) : Off domain H K := by
  intro q hq
  rw [h q (fun m => hq (List.mem_of_mem_erase m))]
  exact ite_eq_right (fun e : q = p => hq (e ▸ mem))

theorem count_mono {X Y : Hash → Prop} {domain : List Bytes} {H : Hash}
    (h : ∀ K, Off domain H K → X K → Y K) : count X domain H ≤ count Y domain H := by
  induction domain generalizing H with
  | nil =>
    simp only [count]
    by_cases x : X H
    · simp [x,h H (Off.refl _ _) x]
    · simp [x]
  | cons p domain ih =>
    refine sum_mono fun v _ => ih fun K off x => h K (fun q hq => ?_) x
    rw [off q (fun m => hq (List.mem_cons_of_mem _ m))]
    exact ite_eq_right (fun e : q = p => hq (e ▸ List.mem_cons_self ..))

theorem count_true (domain : List Bytes) (H : Hash) :
    count (fun _ => True) domain H = modulus ^ domain.length := by
  induction domain generalizing H with
  | nil => simp [count]
  | cons p domain ih => simp only [count,ih,sum_const,List.length_cons]; rw [Nat.pow_succ,Nat.mul_comm]

theorem count_false (domain : List Bytes) (H : Hash) : count (fun _ => False) domain H = 0 := by
  induction domain generalizing H with
  | nil => simp [count]
  | cons p domain ih => simp only [count,ih,sum_const]; rfl

theorem count_le (X : Hash → Prop) (domain : List Bytes) (H : Hash) :
    count X domain H ≤ modulus ^ domain.length :=
  count_true domain H ▸ count_mono fun _ _ _ => trivial

theorem count_zero {X : Hash → Prop} {domain : List Bytes} {H : Hash}
    (h : ∀ K, Off domain H K → ¬ X K) : count X domain H = 0 :=
  Nat.le_zero.mp (count_false domain H ▸ count_mono h)

/-- Any question can be sampled first. -/
theorem count_first (X : Hash → Prop) {domain : List Bytes} {p : Bytes} (mem : p ∈ domain)
    (H : Hash) :
    count X domain H = sum modulus fun v => count X (domain.erase p) (set H p v) := by
  induction domain generalizing H with
  | nil => contradiction
  | cons q domain ih =>
    by_cases h : q = p
    · subst h; simp only [List.erase_cons_head]; rfl
    · have rest : p ∈ domain := (List.mem_cons.mp mem).resolve_left (Ne.symm h)
      rw [List.erase_cons_tail (by simpa using h)]
      simp only [count,ih rest]
      rw [sum_swap]
      exact sum_congr fun v _ => sum_congr fun u _ => by rw [set_comm H h]

private theorem sum_injective {n m : Nat} {P : Nat → Prop} [DecidablePred P] (g : Nat → Nat)
    (below : ∀ v, P v → g v < m) (inj : ∀ v w, P v → P w → g v = g w → v = w) :
    sum n (fun v => if P v then 1 else 0) ≤ m := by
  have len : sum n (fun v => if P v then 1 else 0) = ((List.range n).filter (P ·)).length := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum,ih,List.range_succ,List.filter_append,List.length_append]
      by_cases h : P n <;> simp [h]
  rw [len,←List.length_map (f := g)]
  conv => rhs; rw [←List.length_range (n := m)]
  apply List.Nodup.length_le_of_subset
  · rw [List.Nodup,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range.filter _)
    intro a b ha hb ne e
    exact ne (inj a b (by simpa using (List.mem_filter.mp ha).2)
      (by simpa using (List.mem_filter.mp hb).2) e)
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (below v (by simpa using (List.mem_filter.mp hv).2))

open Classical in
/-- A root leaves free only the field bits and the forced bit. -/
theorem root_count (n bits c : Nat) :
    sum n (fun v => if root bits v = c then 1 else 0) ≤ 2^(bits+1) := by
  refine sum_injective (fun v => 2^bits * (v.testBit 161).toNat + v % 2^bits) ?_ ?_
  · intro v _
    have := Nat.mod_lt v (Nat.two_pow_pos bits)
    cases v.testBit 161 <;> simp only [Bool.toNat_true,Bool.toNat_false,Nat.pow_succ] <;> omega
  · intro v w hv hw eq
    have pos := Nat.two_pow_pos bits
    have low := congrArg (· % 2^bits) eq
    have high := congrArg (· / 2^bits) eq
    simp only [Nat.mul_add_mod,Nat.mod_mod,Nat.mul_add_div pos,
      Nat.div_eq_of_lt (Nat.mod_lt _ pos),Nat.add_zero] at low high
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases small : i < bits
    · have := congrArg (·.testBit i) low
      simpa [Nat.testBit_mod_two_pow,small] using this
    · by_cases forced : i = 161
      · subst forced
        revert high
        cases v.testBit 161 <;> cases w.testBit 161 <;> decide
      · have := congrArg (·.testBit (i-bits)) (hv.trans hw.symm)
        change ((2^161 ||| v) >>> bits).testBit _ = ((2^161 ||| w) >>> bits).testBit _ at this
        rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,show bits + (i-bits) = i by omega,
          Nat.testBit_or,Nat.testBit_or,Nat.testBit_two_pow_of_ne (Ne.symm forced)] at this
        simpa only [Bool.false_or] using this

/-- One of the `R` slots from `v` on is one of the `n` slots from `a` on. -/
private def Touch (R a n v : Nat) : Prop := ∃ i < R, ∃ x, (v+i) % modulus = x % modulus ∧ a ≤ x ∧ x < a+n

open Classical in
/-- So many hashes have a record behind them that takes one of these slots. -/
private theorem touch_count (R a n : Nat) : sum modulus (fun v => if Touch R a n v then 1 else 0) ≤ n + R := by
  have small : sum modulus (fun v => if Touch R a n v then 1 else 0) =
      sum modulus (fun v => if v < modulus ∧ Touch R a n v then 1 else 0) :=
    sum_congr fun v lt => by simp only [lt,true_and]
  rw [small]
  -- counted from `R` slots before `a` on
  refine sum_injective (fun v => (v + R + (modulus - a % modulus)) % modulus) ?_ ?_
  · rintro v ⟨lt,i,hi,x,e,ge,below⟩
    unfold modulus at *
    omega
  · rintro v w ⟨hv,_⟩ ⟨hw,_⟩ e
    unfold modulus at *
    omega

/-- Each new question can hit the record of every earlier one. -/
def pairs : Nat → Nat → Nat
  | _, 0 => 0
  | t, r+1 => t + pairs (t+1) r

theorem pairs_mono (r : Nat) {t u : Nat} (h : t ≤ u) : pairs t r ≤ pairs u r := by
  induction r generalizing t u with
  | zero => exact Nat.le_refl _
  | succ r ih => exact Nat.add_le_add h (ih (by omega))

theorem pairs_closed (t r : Nat) : 2 * pairs t r + r = 2 * (r * t) + r * r := by
  induction r generalizing t with
  | zero => simp [pairs]
  | succ r ih =>
    have := ih (t+1)
    simp only [pairs,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at this ⊢
    omega

/-- A collision, whether or not the hash that strikes a fixed range leads from one. -/
private def Bad (H : Hash) (R : Risk) (asked : List Bytes) : Prop :=
  (∃ p ∈ asked, ∃ q ∈ asked, p ≠ q ∧ R.Meet (H.word p) (H.word q)) ∨ ∃ p ∈ asked, R.Strikes (H.word p)

private theorem Meets.bad {H : Hash} {R : Risk} {asked : List Bytes} (h : Meets H R asked) : Bad H R asked :=
  h.imp id fun ⟨p,leads,strikes⟩ => ⟨p,leads.asked,strikes⟩

private theorem bad_congr {H K : Hash} {R : Risk} {a b : List Bytes}
    (same : ∀ p, p ∈ a ↔ p ∈ b) (words : ∀ p ∈ a, H.word p = K.word p) : Bad H R a → Bad K R b := by
  rintro (⟨p,hp,q,hq,ne,eq⟩ | ⟨p,hp,eq⟩)
  · exact .inl ⟨p,(same p).mp hp,q,(same q).mp hq,ne,by rw [←words p hp,←words q hq]; exact eq⟩
  · exact .inr ⟨p,(same p).mp hp,by rw [←words p hp]; exact eq⟩

theorem Risk.Meet.symm {R : Risk} {v w : Nat} : R.Meet v w → R.Meet w v
  | .inl e => .inl e.symm
  | .inr ⟨i,hi,j,hj,e⟩ => .inr ⟨j,hj,i,hi,e.symm⟩

open Classical in
private theorem meet_count (R : Risk) (w : Nat) :
    sum modulus (fun v => if R.Meet v w then 1 else 0) ≤ 2 * (2^R.fieldBits + R.reach) := by
  refine Nat.le_trans (sum_mono (g := fun v => (if root R.fieldBits v = root R.fieldBits w then 1 else 0) +
    (if Touch R.reach w R.reach v then 1 else 0)) ?_) ?_
  · intro v _
    by_cases a : root R.fieldBits v = root R.fieldBits w
    · rw [ite_eq_left (show R.Meet v w from .inl a),ite_eq_left a]; omega
    by_cases b : ∃ i < R.reach, ∃ j < R.reach, (v+i) % modulus = (w+j) % modulus
    · obtain ⟨i,hi,j,hj,e⟩ := b
      rw [ite_eq_left (show Touch R.reach w R.reach v from ⟨i,hi,w+j,e,Nat.le_add_right _ _,Nat.add_lt_add_left hj _⟩)]
      split <;> omega
    · rw [ite_eq_right (show ¬ R.Meet v w from fun h => h.elim a b)]; omega
  · rw [sum_add]
    refine Nat.le_trans (Nat.add_le_add (root_count _ _ _) (touch_count _ _ _)) ?_
    rw [Nat.pow_succ]; omega

/-- So many hashes strike the fixed ranges. -/
private def Risk.load (R : Risk) : Nat := (R.fixed.map fun s => s.2 + R.reach).sum

open Classical in
private theorem strikes_count (R : Risk) : sum modulus (fun v => if R.Strikes v then 1 else 0) ≤ R.load := by
  obtain ⟨b,r,l,n⟩ := R
  induction l with
  | nil =>
    rw [sum_congr (g := fun _ => 0) fun v _ => ite_eq_right (by rintro ⟨_,_,_,m,_⟩; cases m),sum_const]
    exact Nat.zero_le _
  | cons s l ih =>
    refine Nat.le_trans (sum_mono (g := fun v =>
      (if Touch r s.1 s.2 v then 1 else 0) + (if Risk.Strikes ⟨b,r,l,n⟩ v then 1 else 0)) ?_)
      (by rw [sum_add]; exact Nat.add_le_add (touch_count _ _ _) ih)
    intro v _
    split
    · next h =>
      obtain ⟨i,hi,t,m,le,lt⟩ := h
      rcases List.mem_cons.mp m with rfl | m
      · rw [ite_eq_left (show Touch r t.1 t.2 v from ⟨i,hi,_,(Nat.mod_mod _ _).symm,le,lt⟩)]
        omega
      · rw [ite_eq_left (show Risk.Strikes ⟨b,r,l,n⟩ v from ⟨i,hi,t,m,le,lt⟩)]
        omega
    · omega

open Classical in
private theorem hits_count (R : Risk) (H : Hash) (known : List Bytes) :
    sum modulus (fun v => if (∃ q ∈ known, R.Meet v (H.word q)) ∨ R.Strikes v then 1 else 0)
      ≤ known.length * (2 * (2^R.fieldBits + R.reach)) + R.load := by
  induction known with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,Nat.zero_add]
    refine Nat.le_trans (Nat.le_of_eq (sum_congr (g := fun v => if R.Strikes v then 1 else 0) fun v _ => ?_)) (strikes_count R)
    simp only [List.not_mem_nil,false_and,exists_false,false_or]
  | cons q known ih =>
    refine Nat.le_trans (sum_mono (g := fun v =>
      (if (∃ q ∈ known, R.Meet v (H.word q)) ∨ R.Strikes v then 1 else 0) + (if R.Meet v (H.word q) then 1 else 0)) ?_) ?_
    · intro v _
      by_cases a : R.Meet v (H.word q)
      · rw [ite_eq_left a]; split <;> omega
      · rw [ite_eq_right a]
        by_cases b : (∃ q ∈ known, R.Meet v (H.word q)) ∨ R.Strikes v
        · rw [ite_eq_left b]; split <;> omega
        · rw [ite_eq_right b,ite_eq_right]
          · omega
          · rintro (⟨p,m,meet⟩ | s)
            · rcases List.mem_cons.mp m with rfl | m
              · exact a meet
              · exact b (.inl ⟨p,m,meet⟩)
            · exact b (.inr s)
    · rw [sum_add,List.length_cons,Nat.succ_mul]
      have := meet_count R (H.word q)
      omega

open Classical in
private theorem birthday {α : Type u} (R : Risk) (g : Game α) :
    ∀ (known domain : List Bytes) (H : Hash) (r : Nat), domain.Nodup →
    (∀ p ∈ known, p ∉ domain) →
    (∀ K, Off domain H K → ∀ p ∈ g.asked K, p ∈ known ∨ p ∈ domain) →
    (∀ K, Off domain H K → (g.asked K).length ≤ r) →
    ¬ Bad H R known →
    modulus * count (fun K => Bad K R (known ++ g.asked K)) domain H ≤
      (2 * (2^R.fieldBits + R.reach) * pairs known.length r + r * R.load) * modulus ^ domain.length := by
  induction g with
  | done a =>
    intro known domain H r _ away _ _ safe
    rw [count_zero]
    · exact Nat.zero_le _
    · intro K off bad
      refine safe (bad_congr (by simp [Game.asked]) ?_ bad)
      intro p hp
      exact off p (away p (by simpa [Game.asked] using hp))
  | ask p next ih =>
    intro known domain H r nodup away cover budget safe
    obtain ⟨r,rfl⟩ : ∃ s, r = s+1 := by
      have := budget H (Off.refl _ _)
      simp only [Game.asked,List.length_cons] at this
      exact ⟨r-1,by omega⟩
    by_cases old : p ∈ known
    · have word : ∀ K, Off domain H K → K.word p = H.word p := fun K off => off p (away p old)
      have step := ih (H.word p) known domain H r nodup away
        (fun K off q hq => cover K off q (by simp only [Game.asked,word K off]; exact List.mem_cons_of_mem _ hq))
        (fun K off => by
          have := budget K off
          simp only [Game.asked,word K off,List.length_cons] at this
          omega) safe
      refine Nat.le_trans (Nat.mul_le_mul_left _ (count_mono ?_)) (Nat.le_trans step ?_)
      · intro K off
        refine bad_congr (fun q => ?_) (fun _ _ => rfl)
        simp only [Game.asked,word K off,List.mem_append,List.mem_cons]
        constructor
        · rintro (h | rfl | h)
          · exact .inl h
          · exact .inl old
          · exact .inr h
        · rintro (h | h)
          · exact .inl h
          · exact .inr (.inr h)
      · refine Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (Nat.mul_le_mul_right _ (Nat.le_succ _)))
        exact Nat.le_trans (pairs_mono r (Nat.le_succ _)) (Nat.le_add_left ..)
    · have mem : p ∈ domain := (cover H (Off.refl _ _) p (List.mem_cons_self ..)).resolve_left old
      have len : domain.length = (domain.erase p).length + 1 := by
        rw [List.length_erase_of_mem mem]
        have := List.length_pos_of_mem mem
        omega
      rw [count_first _ mem,←sum_mul]
      let M := modulus ^ (domain.erase p).length
      let hit := fun v => (∃ q ∈ known, R.Meet v (H.word q)) ∨ R.Strikes v
      have each : ∀ v < modulus,
          modulus * count (fun K => Bad K R (known ++ (Game.ask p next).asked K))
            (domain.erase p) (set H p v) ≤
          modulus * M * (if hit v then 1 else 0) + (2 * (2^R.fieldBits + R.reach) * pairs (known.length+1) r + r * R.load) * M := by
        intro v hv
        by_cases h : hit v
        · rw [ite_eq_left h,Nat.mul_one]
          exact Nat.le_trans (Nat.mul_le_mul_left _ (count_le _ _ _)) (Nat.le_add_right ..)
        rw [ite_eq_right h,Nat.mul_zero,Nat.zero_add]
        have here : ∀ K, Off (domain.erase p) (set H p v) K → K.word p = v := fun K off => by
          rw [off p nodup.not_mem_erase]
          rw [set_word,ite_eq_left rfl,Nat.mod_eq_of_lt hv]
        have keep : ∀ q ∈ known, (set H p v).word q = H.word q := fun q hq =>
          ite_eq_right (fun e : q = p => old (e ▸ hq))
        have self : (set H p v).word p = v := here _ (Off.refl _ _)
        have step := ih v (p::known) (domain.erase p) (set H p v) r (nodup.erase _) ?_ ?_ ?_ ?_
        · refine Nat.le_trans (Nat.mul_le_mul_left _ (count_mono ?_)) step
          intro K off
          refine bad_congr (fun q => ?_) (fun _ _ => rfl)
          simp only [Game.asked,here K off,List.mem_append,List.mem_cons]
          constructor
          · rintro (h | h | h)
            · exact .inl (.inr h)
            · exact .inl (.inl h)
            · exact .inr h
          · rintro ((h | h) | h)
            · exact .inr (.inl h)
            · exact .inl h
            · exact .inr (.inr h)
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact nodup.not_mem_erase
          · exact fun m => away q hq (List.mem_of_mem_erase m)
        · intro K off q hq
          have := cover K (off.set mem) q (by simp only [Game.asked,here K off]; exact List.mem_cons_of_mem _ hq)
          by_cases e : q = p
          · exact .inl (List.mem_cons.mpr (.inl e))
          · exact this.elim (fun h => .inl (List.mem_cons_of_mem _ h))
              (fun h => .inr ((List.mem_erase_of_ne e).mpr h))
        · intro K off
          have := budget K (off.set mem)
          simp only [Game.asked,here K off,List.length_cons] at this
          omega
        · rintro (⟨a,ha,b,hb,ne,eq⟩ | ⟨a,ha,eq⟩)
          · rcases List.mem_cons.mp ha with ea | ka <;> rcases List.mem_cons.mp hb with eb | kb
            · exact ne (ea.trans eb.symm)
            · exact h (.inl ⟨b,kb,by rwa [ea,self,keep b kb] at eq⟩)
            · exact h (.inl ⟨a,ka,by rw [eb,self,keep a ka] at eq; exact eq.symm⟩)
            · exact safe (.inl ⟨a,ka,b,kb,ne,by rwa [keep a ka,keep b kb] at eq⟩)
          · rcases List.mem_cons.mp ha with ea | ka
            · exact h (.inr (by rwa [ea,self] at eq))
            · exact safe (.inr ⟨a,ka,by rwa [keep a ka] at eq⟩)
      refine Nat.le_trans (sum_mono each) ?_
      rw [sum_add,sum_mul,sum_const,len,
        show modulus ^ ((domain.erase p).length+1) = M * modulus from Nat.pow_succ ..]
      refine Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hits_count R H known)) _) ?_
      apply Nat.le_of_eq
      change _ = (_ * (known.length + pairs (known.length+1) r) + (r+1) * _) * _
      generalize 2 * (2^R.fieldBits + R.reach) = c
      generalize R.load = d
      simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
      ac_rfl

/-- The birthday bound, as a count of hash functions. The named inputs lie outside of the random part, and there the hash
    is keccak. -/
theorem collision_count {α : Type u} (R : Risk) (q : Nat) (g : Game α) {domain : List Bytes}
    (nodup : domain.Nodup) (away : ∀ p ∈ R.named, p ∉ domain) (cover : ∀ H, ∀ p ∈ g.asked H, p ∈ R.named ∨ p ∈ domain)
    (budget : ∀ H, (g.asked H).length ≤ q) (H : Hash) (agree : ∀ p ∈ R.named, H.word p = EVM.keccak p) (clean : R.Clean) :
    count (fun K => Collides K R (g.asked K)) domain H * 2^256 ≤ R.cost q * modulus ^ domain.length := by
  have h := birthday R g R.named domain H q nodup away (fun K _ p hp => cover K p hp) (fun K _ => budget K) (by
    rintro (⟨p,mp,r,mr,ne,meet⟩ | ⟨p,mp,strikes⟩)
    · rw [agree p mp,agree r mr] at meet; exact clean.1 p mp r mr ne meet
    · rw [agree p mp] at strikes; exact clean.2 p mp strikes)
  have closed : 2 * pairs R.named.length q = q * (q-1) + 2 * (q * R.named.length) := by
    have := pairs_closed R.named.length q
    have := Nat.le_mul_self q
    rw [Nat.mul_sub_one]
    omega
  have cost : 2 * (2^R.fieldBits + R.reach) * pairs R.named.length q + q * R.load = R.cost q := by
    unfold Risk.cost Risk.load
    rw [Nat.mul_comm 2,Nat.mul_assoc,closed,Nat.mul_add]
    ac_rfl
  rw [cost] at h
  rw [Nat.mul_comm]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (count_mono fun K off bad => ?_)) h
  rcases bad with meets | ⟨b,mb,ne⟩
  · exact meets.bad
  · exact absurd (by rw [off b (away b mb)]; exact agree b mb) ne

/-- Two natural counts over the same total, as a probability. -/
theorem Pr_le {X : Hash → Prop} {domain : List Bytes} {H : Hash} {a b : Nat} (pos : 0 < b)
    (h : count X domain H * b ≤ a * modulus ^ domain.length) : Pr domain H X ≤ (a : Rat) / b := by
  have total : (0 : Rat) < (modulus ^ domain.length : Nat) :=
    Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have den : (0 : Rat) < b := Rat.natCast_pos.mpr pos
  refine Rat.le_of_mul_le_mul_right (c := (modulus ^ domain.length : Nat) * (b : Rat)) ?_
    (Rat.mul_pos total den)
  have left : Pr domain H X * ((modulus ^ domain.length : Nat) * (b : Rat)) =
      (count X domain H * b : Nat) := by
    rw [Pr,←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt total),Rat.natCast_mul]
  have right : (a : Rat) / b * ((modulus ^ domain.length : Nat) * (b : Rat)) =
      (a * modulus ^ domain.length : Nat) := by
    rw [Rat.mul_comm (modulus ^ domain.length : Nat),←Rat.mul_assoc,
      Rat.div_mul_cancel (Rat.ne_of_gt den),←Rat.natCast_mul]
  rw [left,right]
  exact Rat.natCast_le_natCast.mpr h

/-- Sound storage for a whole game. `Good` is any property of the outcome
    that the package proves for every hash without collisions. -/
theorem storage_sound {α : Type u} (R : Risk) (plain : R.named = []) (g : Game α) (q : Nat)
    (budget : ∀ H, (g.asked H).length ≤ q) (Good : Hash → Prop)
    (conforms : ∀ H, ¬ Collides H R (g.asked H) → Good H)
    {domain : List Bytes} (nodup : domain.Nodup)
    (cover : ∀ H, ∀ p ∈ g.asked H, p ∈ domain) (H : Hash) :
    Pr domain H (fun K => ¬ Good K) ≤ ((R.cost q : Nat) : Rat) / (2^256 : Nat) := by
  apply Pr_le (by decide)
  refine Nat.le_trans (Nat.mul_le_mul_right _ (count_mono ?_))
    (collision_count R q g nodup (by simp [plain]) (fun H p m => .inr (cover H p m)) budget H (by simp [plain])
      ⟨by simp [plain],by simp [plain]⟩)
  exact fun K _ bad => Classical.byContradiction fun safe => bad (conforms K safe)

private theorem exists_nodup (l : List Bytes) : ∃ d : List Bytes, d.Nodup ∧ ∀ p ∈ l, p ∈ d := by
  induction l with
  | nil => exact ⟨[],List.nodup_nil,by simp⟩
  | cons p l ih =>
    obtain ⟨d,nodup,sub⟩ := ih
    by_cases h : p ∈ d
    · exact ⟨d,nodup,fun q hq => (List.mem_cons.mp hq).elim (· ▸ h) (sub q)⟩
    · exact ⟨p::d,List.nodup_cons.mpr ⟨h,nodup⟩,fun q hq => (List.mem_cons.mp hq).elim
        (· ▸ List.mem_cons_self ..) fun m => List.mem_cons_of_mem _ (sub q m)⟩

/-- A suitable `domain` always exists, so the bound is never vacuous. -/
theorem Game.exists_domain {α : Type u} (g : Game α) :
    ∃ domain : List Bytes, domain.Nodup ∧ ∀ H, ∀ p ∈ g.asked H, p ∈ domain := by
  obtain ⟨d,nodup,sub⟩ := exists_nodup g.domain
  exact ⟨d,nodup,fun H p h => sub p (g.asked_domain H p h)⟩

end Hence.Core.Storage
