import amm.Loop
namespace AMM.Newton
open Dispatch (M)
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

-- Splice the two byte slices at MSTORE. At exit observe the local memory
-- and the resulting approximation, before the caller-specific return jump.
def loop (l : Layout) (e : Frame) : Nat → Store → Result
  | 0, _ => .unsupported
  | n+1, m =>
    match slice e l.start m with
    | .revert => .revert
    | .ok t [255,c] [] =>
      if c ≠ l.counter then .unsupported else
      match tail l e t with
      | .ok u [] [] => .ok u [u l.current] []
      | .ok u [255,d] [] => if d = l.counter then loop l e n u else .unsupported
      | _ => .unsupported
    | _ => .unsupported

def WordMemory (m : Store) := ∀ k, m k < M
theorem storeWord {m : Store} (h : WordMemory m) (k : Nat) {v : Nat} (hv : v < M) :
    WordMemory (put m k v) := by
  intro i
  unfold put
  split
  · exact hv
  · exact h _

structure Body (l : Layout) (e : Frame) (f : Nat → Nat) (P : Store → Prop) : Prop where
  disjoint : l.current ≠ l.counter
  ok : ∀ m, tail l e m = controls l m
  inc : ∀ m i, P m → P (put m l.counter i)
  step : ∀ m, WordMemory m → P m →
    slice e l.start m = .revert ∨
    ∃ t, slice e l.start m = .ok t [255,l.counter] [] ∧
      WordMemory t ∧ P t ∧ t l.prev = m l.current ∧
      t l.current = f (m l.current) ∧ t l.counter = m l.counter

def fits (f guard : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, x =>
    let y := f x
    guard x != 0 && ((decide (y ≤ x+1) && decide (x ≤ y+1)) || fits f guard n y)

def success : Result → Nat
  | .ok _ _ _ => 1
  | _ => 0

theorem safeBytes {l : Layout} {e : Frame} {f : Nat → Nat} {P : Store → Prop}
    (b : Body l e f P) (guard : Nat → Nat)
    (matchGuard : ∀ m, P m → success (slice e l.start m) = guard (m l.current))
    (n : Nat) (m : Store) (words : WordMemory m)
    (h : P m) (left : m l.counter + n = 255) (pos : 0 < n) :
    (loop l e n m = .revert ∧ fits f guard n (m l.current) = false) ∨
    ∃ t, loop l e n m = .ok t [Curve.iterate f n (m l.current)] [] := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    rw [loop]
    rcases b.step m words h with err | ⟨t,eq,wt,pt,prev,cur,count⟩
    · rw [err]
      have bad := matchGuard m h
      rw [err] at bad
      left
      exact ⟨rfl,by simp [fits,← bad,success]⟩
    have small : t l.counter < 255 := by omega
    simp only [eq,ne_eq,not_true_eq_false,ite_false,b.ok,
      controlSpec l t (wt _) (wt _) small,prev,cur,count,Curve.iterate,
      Bool.and_eq_true,decide_eq_true_eq]
    by_cases stop : f (m l.current) ≤ m l.current+1 ∧ m l.current ≤ f (m l.current)+1
    · right
      exact ⟨t,by simp [stop,cur]⟩
    let u := put t l.counter (m l.counter+1)
    have value : u l.current = f (m l.current) := by simp [u,put,b.disjoint,cur]
    have inc : u l.counter = m l.counter + 1 := by simp [u,put]
    cases n with
    | zero =>
      right
      exact ⟨u,by simp [stop,left,Curve.iterate,u,put,b.disjoint,cur]⟩
    | succ k =>
      have more : m l.counter+1 ≠ 255 := by omega
      have wu : WordMemory u := storeWord wt _ (Nat.lt_of_le_of_lt (by omega : m l.counter+1 ≤ 255) (by decide))
      have r := ih u wu (b.inc t _ pt) (by omega) (by omega)
      rw [value] at r
      simp only [stop,ite_false,more,ite_true]
      rcases r with ⟨err,fail⟩|ok
      · left
        refine ⟨err,?_⟩
        rw [fits]
        have no : (decide (f (m l.current) ≤ m l.current+1) && decide (m l.current ≤ f (m l.current)+1)) = false := by
          apply Bool.eq_false_iff.mpr
          intro cond
          apply stop
          simpa only [Bool.and_eq_true,decide_eq_true_eq] using cond
        simp [no,fail]
      · exact Or.inr ok

def initD (a x y z : Nat) (m : Store) :=
  m 704 = 3*x ∧ m 736 = 3*y ∧ m 768 = 3*z ∧ m 640 = a*(x+y+z) ∧ m 672 = a-1

theorem bodyD (e : Frame) (a x y z : Nat) :
    Body layoutD e (nextD a x y z) (initD a x y z) := by
  refine ⟨by decide,controlD e,?_,?_⟩
  · intro m i h
    simpa [initD,layoutD,put] using h
  · intro m hm h
    obtain ⟨u,v,w,j,k⟩ := h
    rcases dCorrect e m a x y z hm u v w j k with err|⟨eq,hp,hn⟩
    · exact Or.inl err
    right
    refine ⟨_,eq,storeWord (storeWord (storeWord hm _ hp) _ (hm _)) _ hn,?_⟩
    simp [initD,put,layoutD,u,v,w,j,k]

def initY (a x z d : Nat) (m : Store) :=
  m 928 = d*d/(3*x)*d/(3*z)*d/(3*a) ∧ m 1088 = x+z+d/a ∧ m 640 = d

theorem bodyY (e : Frame) (a x z d : Nat) :
    Body layoutY e (nextY a x z d) (initY a x z d) := by
  refine ⟨by decide,controlY e,?_,?_⟩
  · intro m i h
    simpa [initY,layoutY,put] using h
  · intro m hm h
    obtain ⟨u,v,w⟩ := h
    rcases yCorrect e m a x z d hm u v w with err|⟨eq,hn⟩
    · exact Or.inl err
    right
    refine ⟨_,eq,storeWord (storeWord hm _ (hm _)) _ hn,?_⟩
    simp [initY,put,layoutY,u,v,w]

def memD (a x y z d : Nat) : Store
  | 576 => d
  | 640 => a*(x+y+z)
  | 672 => a-1
  | 704 => 3*x
  | 736 => 3*y
  | 768 => 3*z
  | _ => 0

def memY (a x z d y : Nat) : Store
  | 1152 => y
  | 928 => d*d/(3*x)*d/(3*z)*d/(3*a)
  | 1088 => x+z+d/a
  | 640 => d
  | _ => 0

def guardD (a x y z d : Nat) := success (dStep (memD a x y z d))
def guardY (a x z d y : Nat) := success (yStep (memY a x z d y))

theorem passed (v : Nat) (r : Result) :
    success (reject v r) = if v = 0 then success r else 0 := by
  by_cases h : v = 0 <;> simp [reject,branch,h,success]

theorem guardMatchesD (e : Frame) (a x y z : Nat) (m : Store) (h : initD a x y z m) :
    success (slice e layoutD.start m) = guardD a x y z (m layoutD.current) := by
  obtain ⟨u,v,w,j,k⟩ := h
  rw [show layoutD.start = 1912 by rfl,bytesD]
  simp only [guardD,dStep,memD,layoutD,times,plus,divide,passed,u,v,w,j,k]
  simp only [success]

theorem guardMatchesY (e : Frame) (a x z d : Nat) (m : Store) (h : initY a x z d m) :
    success (slice e layoutY.start m) = guardY a x z d (m layoutY.current) := by
  obtain ⟨u,v,w⟩ := h
  rw [show layoutY.start = 6980 by rfl,bytesY]
  simp only [guardY,yStep,memY,layoutY,times,plus,minus,divide,passed,u,v,w]
  simp only [success]

theorem computeD (e : Frame) (a x y z : Nat) (m : Store) (words : WordMemory m)
    (init : initD a x y z m) (start : m 576 = x+y+z) (i : m 800 = 0) :
    (loop layoutD e 255 m = .revert ∧ fits (nextD a x y z) (guardD a x y z) 255 (x+y+z) = false) ∨
       ∃ t, loop layoutD e 255 m = .ok t [Curve.solveD a x y z] [] := by
  have r := safeBytes (bodyD e a x y z) _ (guardMatchesD e a x y z) 255 m words init (by simp [layoutD,i]) (by decide)
  rw [show m layoutD.current = x+y+z from start] at r
  exact r

theorem computeY (e : Frame) (a x z d : Nat) (m : Store) (words : WordMemory m)
    (init : initY a x z d m) (start : m 1152 = d) (i : m 1184 = 0) :
    (loop layoutY e 255 m = .revert ∧ fits (nextY a x z d) (guardY a x z d) 255 d = false) ∨
       ∃ t, loop layoutY e 255 m = .ok t [Curve.solveY a x z d] [] := by
  have r := safeBytes (bodyY e a x z d) _ (guardMatchesY e a x z d) 255 m words init (by simp [layoutY,i]) (by decide)
  rw [show m layoutY.current = d from start] at r
  exact r
#print axioms computeD
#print axioms computeY
end AMM.Newton
