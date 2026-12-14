import FormalEVM.Stable.Roots
import FormalEVM.Stable.Pay
import FormalEVM.Stable.CalcPaths

namespace FormalEVM.Stable
open EVM DSL.Examples.StableMath Roots

namespace Calc
variable {x y z dx d u v input output px py unitOut wl wh rate : Nat}

private theorem scaled_weight (bx : x ≤ reserveMax) (by' : y ≤ reserveMax) :
    27*x*y < modulus :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 27 bx) by') (by decide)

private theorem normalized (bx : x ≤ reserveMax) (by' : y ≤ reserveMax) :
    y*(x*27%modulus)%modulus = 27*x*y := by
  have first : x*27 < modulus :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ bx) (by decide)
  rw [Nat.mod_eq_of_lt first,Nat.mul_comm x,Nat.mul_comm y,Nat.mod_eq_of_lt (scaled_weight bx by')]

/-- From the normalized input on the stack to the unique invariant root.
    Only the product split, not either individual limb, is significant. -/
theorem invariantRoot (i : Input) (e : Storage.Env) (s : Storage.State)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (bx : x ≤ reserveMax) (by' : y ≤ reserveMax) (bz : z ≤ reserveMax)
    (small : dx < cap) (solved : solveD x y z = some d) :
    ∃ gas l h r, Storage.Plain code i e (priceStart x y z dx input output px py unitOut) s gas
      ⟨887,[d],scratch [x,y,z,0,input,output,px,py,unitOut,0,x+dx,0,l,h,r]⟩ s := by
  have a := reserve_word bx
  have b := reserve_word by'
  have c := reserve_word bz
  have rateBound := Predicate.sum_fits bx by' bz
  have p := prices i e s dx x y z input output px py unitOut a a b c a b c
  rw [normalized bx by',Nat.mod_eq_of_lt (scaled_safe dx small bx by' bz).1,
    Nat.mod_eq_of_lt (show y+x < modulus by omega),show z+(y+x) = x+y+z by omega,
    Nat.mod_eq_of_lt (show x+y+z < modulus by omega),Nat.mod_eq_of_lt rateBound] at p
  have q := Storage.join p (forD i e s _ _ _ _ _ _ _ _ _ _ _ _ rateBound rateBound)
  have splitWeight : z*(27*x*y)%modulus + modulus*Wide.high z (27*x*y) = weight x y z := by
    rw [Wide.product c (scaled_weight bx by'),weight,Nat.mul_comm z]
  obtain ⟨g,root⟩ := dRoot (input := input) (output := output) (px := px) (py := py)
    (unitOut := unitOut) (u := x+dx) i e s hx hy hz bx by' bz solved
    (Wide.low_lt _) (Wide.high_lt c (scaled_weight bx by')) splitWeight rfl
  unfold priceStart
  rw [ite_eq_left small,ite_eq_left small]
  exact ⟨_,_,_,_,Storage.join q root⟩

private theorem normalizeY (bz : z ≤ reserveMax) (early : u < 2^121) :
    (27*(z*u%modulus))%modulus = 27*u*z := by
  have first : z*u < modulus :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul bz (Nat.le_of_lt early)) (by decide)
  have last : 27*u*z < modulus :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_of_lt early)) bz) (by decide)
  rw [Nat.mod_eq_of_lt first,Nat.mul_comm z,←Nat.mul_assoc,Nat.mod_eq_of_lt last]

/-- Y is capped at the current outgoing reserve. At that sentinel the
    gross amount is zero, hence a positive minimum rejects the exchange. -/
theorem remainingRoot (i : Input) (e : Storage.Env) (s : Storage.State)
    (hy : 0 < y) (hz : 0 < z) (hu : 0 < u) (hd : 0 < d)
    (by' : y ≤ reserveMax) (bz : z ≤ reserveMax) (bound : d ≤ dMax)
    (limit : 6000*(u+y+z) < modulus) (solved : solveY u z d = some v) :
    ∃ gas dl uz w dh aux, Storage.Plain code i e
      ⟨887,[d],scratch [x,y,z,0,input,output,px,py,unitOut,0,u,0,wl,wh,rate]⟩ s gas
      ⟨1087,[min y v],scratch [x,y,z,dl,input,output,px,py,unitOut,d,u,uz,w,wh,rate,dh,aux]⟩ s := by
  have bu : u < modulus := by omega
  have bw := reserve_word bz
  have db := root_word bound
  have yb := reserve_word by'
  have square := Predicate.square_fits bound
  have p := storedD i e s d x y z input output px py unitOut u wl wh rate bu bw bu bw
  rw [Nat.mod_eq_of_lt square,Nat.add_comm z u,Nat.mod_eq_of_lt (show u+z < modulus by omega),
      Nat.mod_eq_of_lt (show 6000*(u+z) < modulus by omega)] at p
  have q := Storage.join p (forY i e s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bw bu db db db yb yb)
  have parts : d*d*(d*d)%modulus + modulus*Wide.high (d*d) (d*d) = fourth d :=
    (Wide.product square square).trans (Predicate.fourth_square d)
  have solveAt := fun aux => yRoot (input := input) (output := output) (px := px) (py := py)
    (x := x) (unitOut := unitOut) (wh := wh) (rate := rate) (aux := aux)
    i e s hy hz hu hd by' bz bound solved (Wide.low_lt _) (Wide.high_lt square square)
    parts rfl limit (normalizeY bz)
  let aux := (d*((d*((d*d%modulus)/(3*u%modulus))%modulus)/(3*z%modulus))%modulus)/3
  obtain ⟨g,root⟩ := solveAt aux
  have path := Storage.join q root
  exact ⟨_,_,_,_,_,_,Storage.join path (normal i e s _ _)⟩

end Calc

/-- A bytecode-level certificate for the exact D, Y, payout and admin
    computations, including the failed price check and all 256-bit wire inputs. -/
theorem price : PriceTheorem := by
  intro i e s x y z dx input output px py unitOut d v hx hy hz bx by' bz unitFits solved rem
  have hd := d_pos hx hy hz solved
  have bound := root_bound bx by' bz solved
  by_cases small : dx < cap
  · obtain ⟨_,l,h,r,p⟩ := Calc.invariantRoot (input := input) (output := output) (px := px)
      (py := py) (unitOut := unitOut) i e s hx hy hz bx by' bz small solved
    obtain ⟨_,_,_,_,_,_,q⟩ := Calc.remainingRoot (input := input) (output := output)
      (px := px) (py := py) (x := x) (unitOut := unitOut) (wl := l) (wh := h) (rate := r)
      i e s hy hz (by omega) hd by' bz bound (scaled_safe dx small bx by' bz).2 rem
    exact Pay.normal small (reserve_word by') unitFits (Storage.join p q)
  · have one := large_input (u := x+dx) (by omega) hz hd bound
    have eq : v = 1 := Option.some.inj (rem.symm.trans one)
    subst v
    refine Pay.huge (gas := 4) small hy (reserve_word by') unitFits ?_
    unfold priceStart
    rw [ite_eq_right small,ite_eq_right small]
    exact Calc.large i e s _

end FormalEVM.Stable
