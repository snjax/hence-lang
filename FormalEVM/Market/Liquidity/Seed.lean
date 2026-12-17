import FormalEVM.LP.Layout
import FormalEVM.IR.Region

/-! The first two LP writes and their exact gas requirements. The caller
    supplies the deposited amount. No swap pricing or contract image is used. -/
namespace FormalEVM.Market.Liquidity
open EVM Storage IR.Region
open LP (units)

def issued (st : State) (e : Env) (shares : Nat) := st.store e 1 shares

def fresh (st : State) (e : Env) (amount : Nat) : State :=
  (issued st e amount).store e (units e.caller) amount

structure Bill where
  used : Nat
  required : Nat

def simple (g : Nat) : Bill := ⟨g,g⟩
def writing (g : Nat) : Bill := ⟨g,max 2301 g⟩
def seq (a b : Bill) : Bill := ⟨a.used+b.used,max a.required (a.used+b.required)⟩

def priced (before first between second after : Nat) :=
  seq (seq (seq (seq (simple before) (writing first)) (simple between))
    (writing second)) (simple after)

def firstBill (s : State) (e : Env) (eth : Nat) : Bill :=
  priced 6 (price s e 1 eth) 11 (price (issued s e eth) e (units e.caller) eth) (17+18)

end FormalEVM.Market.Liquidity
