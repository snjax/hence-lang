import FormalEVM.CurveLP.Dispatch
import FormalEVM.CurveLP.Binding
import FormalEVM.LP.Meaning

namespace FormalEVM.CurveLP
open EVM IR
open Token (arg)
set_option maxHeartbeats 600000
set_option maxRecDepth 14000

/-- A projection of the nine shared ABI signatures. Only the six balance,
    approval and supply methods share a body entry with V1. -/
def shared : Token.Method → Method
  | .name => .name
  | .symbol => .symbol
  | .decimals => .decimals
  | .totalSupply => .totalSupply
  | .transferFrom => .transferFrom
  | .transfer => .transfer
  | .approve => .approve
  | .allowance => .allowance
  | .balanceOf => .balanceOf

theorem shared_iff (m : Token.Method) (i : Input) :
    Accepts (shared m) i ↔ Token.Accepts m i := by cases m <;> rfl

def resume : Token.Method → Nat
  | .balanceOf => fragment.owner
  | .allowance => fragment.pair
  | .approve => fragment.spender
  | .transfer => fragment.receiver
  | .transferFrom => fragment.fromPair
  | m => body (shared m)

def fee (m : Token.Method) := price (shared m) + LP.addressCost m

variable {m : Token.Method} {i : Input} {s : Storage.State} {e : Storage.Env}

theorem addressPath (ok : Accepts (shared m) i) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e {} s (fee m)
      ⟨if Token.dirty m i = 0 then resume m else 48,LP.stack m i,[]⟩ s := by
  refine Storage.join (enter ok e s) ?_
  cases m with
  | balanceOf => exact Paths.checkBalance i e s
  | approve => exact Paths.checkSpender i e s
  | transfer => exact Paths.checkReceiver i e s
  | transferFrom => exact Paths.checkFrom i e s
  | allowance =>
    simp only [Token.dirty,Nat.or_comm (arg i 36)]
    exact Paths.checkPair i e s
  | _ => exact .refl _ _

theorem beginCall (ok : LP.Decodes m i) (e : Storage.Env) (s : Storage.State) :
    Reached code i e s 512 ⟨resume m,LP.stack m i,[]⟩ s := by
  obtain ⟨a,b⟩ := (LP.decoded_iff _ _).mp ok
  have p := addressPath ((shared_iff m i).mpr a) e s
  rw [ite_eq_left b] at p
  exact ReachedFrom.start p (by cases m <;> decide +kernel)

theorem dirty (ok : Accepts (shared m) i) (bad : ¬LP.Decodes m i)
    (e : Storage.Env) (s : Storage.State) (gas : Nat) :
    Storage.run code i e gas s = Region.denied s (fee m + 5) gas := by
  have d : Token.dirty m i ≠ 0 :=
    fun h => bad ((LP.decoded_iff m i).mpr ⟨(shared_iff m i).mp ok,h⟩)
  have p := addressPath ok e s
  rw [ite_eq_right d] at p
  exact Region.abort rejectValid (by cases m <;> simp [LP.stack]) p gas

end FormalEVM.CurveLP
