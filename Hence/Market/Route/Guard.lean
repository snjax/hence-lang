import Hence.Market.Layout
import Hence.Market.Route.Order
import Hence.Market.RoutePaths
import Hence.Proof.Arithmetic

namespace Hence.Market.Route
open World World.Execution
open DSL.Exchange (Exact)
open DSL.Exchange.Full.Route (Order)
open Peer (word)
set_option maxHeartbeats 500000
set_option maxRecDepth 14000

variable (d : Snapshot) (w : Exact) (peer recipient : Nat) (m : Bytes)

private theorem head : ReadPath code d ⟨start w,[peer,recipient],m⟩ 10
    ⟨Layout.Path.preI.stop+offset w,[peer,EVM.flag (peer = 0),peer,recipient],m⟩ := by
  refine plain fun e s _ => ?_
  cases w
  · exact Paths.preI _ _ _ _ _ _
  · exact Paths.preO _ _ _ _ _ _

private theorem deadline (bad : Nat) : ReadPath code d
    ⟨Layout.Path.preI.stop+offset w+1,[d.owner,peer,bad,peer,recipient],m⟩ 12
    ⟨Layout.Path.preDeadlineI.stop+offset w,[word d.input 100,EVM.flag (d.owner = peer) ||| bad,peer,recipient],m⟩ := by
  refine plain fun e s _ => ?_
  cases w
  · exact Paths.preDeadlineI _ _ _ _ _ _ _ _
  · exact Paths.preDeadlineO _ _ _ _ _ _ _ _

def validationCost : Exact → Nat
  | .input => 81
  | .output => 69

def quotePC : Exact → Nat
  | .input => Layout.routeInputPricing
  | .output => Layout.routeOutputPricing

private theorem validateEnd (k : Kind) :
    ReadPath code d
      ⟨Layout.Path.preDeadlineI.stop+offset k.exact+1,[d.time,word d.input 100,
        EVM.flag (d.owner = peer) ||| EVM.flag (peer = 0),peer,recipient],m⟩
      (validationCost k.exact - 26)
      ⟨if (k.order d.input).admissible (ambient d) peer then quotePC k.exact else 63,
        [peer,recipient],m⟩ := by
  refine plain fun e s _ => ?_
  let bad := EVM.flag (d.owner = peer) ||| EVM.flag (peer = 0)
  obtain ⟨market,w,t⟩ := k
  cases w
  · have h := Paths.guardInput d.input e s d.time (word d.input 100) bad peer recipient m
    simp only [bad,Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt] at h
    split at h <;> rename_i cond
    · rw [ite_eq_left (by simp [Order.admissible,Kind.order,ambient,word]; unfold word at cond; omega)]
      exact h
    · rw [ite_eq_right (by simp [Order.admissible,Kind.order,ambient,word]; unfold word at cond; omega)]
      exact h
  · have h := Paths.guardOutput d.input e s d.time (word d.input 100) bad peer recipient m
    simp only [bad,Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt] at h
    split at h <;> rename_i cond
    · rw [ite_eq_left (by simp [Order.admissible,Kind.order,ambient,word]; unfold word at cond; omega)]
      exact h
    · rw [ite_eq_right (by simp [Order.admissible,Kind.order,ambient,word]; unfold word at cond; omega)]
      exact h

/-- An arbitrary peer address, even one returned by the factory, passes
    exactly the economic conditions of the service-level order. -/
theorem validate (k : Kind) :
    ReadPath code d ⟨start k.exact,[peer,recipient],m⟩ (validationCost k.exact)
      ⟨if (k.order d.input).admissible (ambient d) peer then quotePC k.exact else 63,
         [peer,recipient],m⟩ := by
  have addr := ReadPath.address (d:=d) (c:=code) (pc:=Layout.Path.preI.stop+offset k.exact) (m:=m)
    (xs:=[peer,EVM.flag (peer = 0),peer,recipient])
    (by cases k.exact <;> decide +kernel) (by simp)
  have tm := ReadPath.timestamp (d:=d) (c:=code) (pc:=Layout.Path.preDeadlineI.stop+offset k.exact) (m:=m)
    (xs:=[word d.input 100,EVM.flag (d.owner = peer) ||| EVM.flag (peer = 0),peer,recipient])
    (by cases k.exact <;> decide +kernel) (by simp)
  have a := (head d k.exact peer recipient m).trans addr
  have b := a.trans (deadline d k.exact peer recipient m (EVM.flag (peer = 0)))
  have h := (b.trans tm).trans (validateEnd d peer recipient m k)
  rwa [Nat.add_sub_of_le (show 10+2+12+2 ≤ validationCost k.exact by cases k.exact <;> decide)] at h

end Hence.Market.Route
