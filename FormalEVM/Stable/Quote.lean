import FormalEVM.Stable.Prelude
import FormalEVM.Stable.Price
import FormalEVM.Stable.System

namespace FormalEVM.Stable.Setup
open EVM DSL.Examples.Stable DSL.Examples.StableMath
set_option maxRecDepth 14000
set_option maxHeartbeats 500000

variable {d : Route} {i : Input} {s : DSL.State} {t : Books} {st : Storage.State}

def output (d : Route) (s : DSL.State) (v : Nat) :=
  payout (d.y s - v) (unit d.output)

def charge (d : Route) (s : DSL.State) (v : Nat) :=
  admin (d.y s - v) (unit d.output)

def storedX (d : Route) (s : DSL.State) (n : Nat) :=
  if n * unit d.input < cap then d.u s n else 0

def memory (d : Route) (s : DSL.State) (n v px py dl : Nat) (tail : List Nat) :=
  scratch ([d.x s,d.y s,d.z s,dl,d.input,d.output,px,py,unit d.output,output d s v,
    storedX d s n,charge d s v] ++ tail)

theorem amountBound (i : Input) : arg i 4 < 2^256 := EVM.read_lt 32 _

theorem routeMemory {r v : Nat} (q : Priced d s (arg i 4) (arg i 36) r v)
    (px py dl : Nat) (tail : List Nat) :
    Batch.Scratch (addr d.input) (addr d.output) (output d s v)
      (memory d s (arg i 4) v px py dl tail) := by
  unfold memory
  constructor
  · simp; omega
  · simp
  · rw [listed_val (inputListed d)]
    exact scratch_read rfl (by decide) (by cases d <;> decide)
  · rw [listed_val (outputListed d)]
    exact scratch_read rfl (by decide) (by cases d <;> decide)
  · exact scratch_read rfl (by decide) q.fit

def Allowed (d : Route) (s : DSL.State) (i : Input) :=
  ∃ r v, Priced d s (arg i 4) (arg i 36) r v

attribute [local irreducible] arg scratch memory

private theorem readMinimum (i : Input) : read 32 (i.data.drop 36) = arg i 36 := by
  unfold arg; rfl

-- The generic binder-name linter attempts to normalize the entire symbolic CPU path.
set_option linter.constructorNameAsVariable false in
/-- Exhaustive price outcome for the actual storage read and root-search
    instructions. Rejection rules out *all* witnesses allowed by the DSL. -/
theorem quote (d : Route) (i : Input) (e : Storage.Env) (rep : StorageRep st s)
    (h : Custody s t) (positive : 0 < arg i 4) (limit : 0 < arg i 36) :
    (¬ Allowed d s i ∧ ∃ g stack m final, stack.length ≤ 3 ∧
      Storage.Plain code i e (start d) st g ⟨54,stack,m⟩ final) ∨
    ∃ r v g dl tail, Priced d s (arg i 4) (arg i 36) r v ∧
      Storage.Plain code i e (start d) st g
        ⟨1129,[0,1],memory d s (arg i 4) v (st.current d.input) (st.current d.output) dl tail⟩
        (touched d st) := by
  rcases load i e d rep with ⟨bad,path⟩ | ⟨⟨hx,hy,hz⟩,g1,lead⟩
  · exact .inl ⟨by rintro ⟨_,_,q⟩; exact bad ⟨q.hx,q.hy,q.hz⟩,path⟩
  obtain ⟨r,hd⟩ := d_exists (d.x s) (d.y s) (d.z s)
  have pos := d_pos hx hy hz hd
  have hu : 0 < d.u s (arg i 4) := Nat.add_pos_left hx _
  obtain ⟨v,hv⟩ := y_exists hu hz pos
  have by' : d.y s ≤ reserveMax := h.bounds _ (outputListed d)
  have result := price i e (touched d st) (input := d.input) (output := d.output)
    (px := st.current d.input) (py := st.current d.output) (unitOut := unit d.output)
    (dx := arg i 4 * unit d.input) hx hy hz (h.bounds _ (inputListed d)) by'
    (h.bounds _ (thirdListed d)) (by cases d <;> decide) hd hv
  unfold PriceResult at result
  dsimp only at result
  obtain ⟨g2,body⟩ := result
  rw [readMinimum] at body
  split at body
  next enough =>
    obtain ⟨dl,tail,path⟩ := body
    have low : payout (d.y s-v) (unit d.output) ≤ d.y s-v :=
      Nat.le_trans (Nat.div_le_self ..) (Nat.sub_le ..)
    have word : d.y s < 2^256 := Nat.lt_of_le_of_lt by' (by decide)
    have q : Priced d s (arg i 4) (arg i 36) r v :=
      ⟨hx,hy,hz,solveD_iff.mp hd,(solveY_iff hu hz pos).mp hv,positive,limit,
        by omega,enough,amountBound _,by omega⟩
    refine .inr ⟨r,v,g1+g2,dl,tail,q,?_⟩
    unfold memory
    exact Storage.join lead path
  next short =>
    obtain ⟨m,path⟩ := body
    refine .inl ⟨?_,g1+g2,[output d s v],m,touched d st,by simp,Storage.join lead path⟩
    rintro ⟨a,b,q⟩
    have eq : r = a := Option.some.inj (hd.symm.trans q.hd)
    subst a
    have ev : v = b := Option.some.inj (hv.symm.trans q.hv)
    subst b
    exact short q.enough

end FormalEVM.Stable.Setup
