import Hence.Stable.PayPaths
import Hence.Stable.PriceSpec

namespace Hence.Stable.Pay
open DSL.Examples.StableMath EVM

variable {i : Input} {e : Storage.Env} {s : Storage.State}
  {x y z dx input output px py unitOut d v dl uz wl wh rate dh aux gas : Nat}

private theorem sub {a b : Nat} (ok : b ≤ a) (small : a < modulus) :
    (a+modulus-b)%modulus = a-b := by
  rw [show a+modulus-b = a-b+modulus by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

private theorem rateFloor {g : Nat} (small : g < modulus) :
    ((g + modulus - (g / stableFeeDivisor)) % modulus) / unitOut = payout g unitOut := by
  rw [sub (by omega) small]
  rfl

private theorem adminFloor {g : Nat} (fits : stableAdminDivisor*unitOut < modulus) :
    g/stableFeeDivisor/((stableAdminDivisor*unitOut)%modulus) = admin g unitOut := by
  rw [Nat.mod_eq_of_lt fits,admin,fee,←Nat.div_div_eq_div_mul]

theorem normal (small : dx < cap) (word : y < modulus) (fits : stableAdminDivisor*unitOut < modulus)
    (prefixPath : Storage.Plain code i e (priceStart x y z dx input output px py unitOut) s gas
      ⟨1083,[min y v],scratch [x,y,z,dl,input,output,px,py,unitOut,d,x+dx,uz,wl,wh,rate,dh,aux]⟩ s) :
    PriceResult i e s x y z dx input output px py unitOut v := by
  have p := Storage.join prefixPath
    (standard i e s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ word (by omega) (by omega))
  rw [sub (Nat.min_le_left ..) word,show y-min y v = y-v by omega,rateFloor (by omega),adminFloor fits] at p
  unfold PriceResult
  dsimp only
  by_cases allowed : read 32 (i.data.drop 36) ≤ payout (y-v) unitOut
  · rw [ite_eq_right (Nat.not_lt_of_ge allowed)] at p
    have q := Storage.join p (accept i e s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    simp only [ite_eq_left allowed,ite_eq_left small]
    exact ⟨_,dl,[wl,wh,rate,dh,aux],q⟩
  · rw [ite_eq_left (Nat.lt_of_not_ge allowed)] at p
    simp only [ite_eq_right allowed]
    exact ⟨_,_,p⟩

theorem huge (big : ¬dx < cap) (positive : 0 < y) (word : y < modulus)
    (fits : stableAdminDivisor*unitOut < modulus)
    (prefixPath : Storage.Plain code i e (priceStart x y z dx input output px py unitOut) s gas
       ⟨1083,[1],scratch [x,y,z,0,input,output,px,py,unitOut]⟩ s) :
    PriceResult i e s x y z dx input output px py unitOut 1 := by
  have p := Storage.join prefixPath
    (large i e s _ _ _ _ _ _ _ _ _ word (by omega) (by omega))
  rw [sub positive word,rateFloor (by omega),adminFloor fits] at p
  unfold PriceResult
  dsimp only
  by_cases allowed : read 32 (i.data.drop 36) ≤ payout (y-1) unitOut
  · rw [ite_eq_right (Nat.not_lt_of_ge allowed)] at p
    have q := Storage.join p (maximal i e s _ _ _ _ _ _ _ _ _ _)
    simp only [ite_eq_left allowed,ite_eq_right big]
    exact ⟨_,0,[],q⟩
  · rw [ite_eq_left (Nat.lt_of_not_ge allowed)] at p
    simp only [ite_eq_right allowed]
    exact ⟨_,_,p⟩

end Hence.Stable.Pay
