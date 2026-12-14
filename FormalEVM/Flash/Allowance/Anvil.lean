import FormalEVM.Flash.Allowance.Replay
import FormalEVM.Flash.AnvilHistory

namespace FormalEVM.Flash.Allowance
open World World.Execution
open DSL.Examples.Token (supply)
open Anvil (sender third)
set_option maxRecDepth 16000
set_option maxHeartbeats 620000

local instance : ClientSite := Anvil.site
local instance : Demo.Funder := Anvil.issuer

def calls (amounts : List Nat) := amounts.map Demo.ask

def frames (x y : Nat) (amounts : List Nat) := [poolTx x,clientTx y] ++ calls amounts

/-- Public result for specializing the proved replay to the nonce-2 CREATE
    address used by the local tests. Both dependency sites are supplied. -/
def Checked (n x y : Nat) (amounts : List Nat) (image : Bytes) (cost : Nat)
    (expected : List (Bool × Ledger)) : Prop :=
  image = init n ∧ ∃ r p c rs last t,
    Launch n (third sender) Anvil.lender Anvil.asset sender r ∧ r.paid = cost ∧
    Receipt n x y (calls amounts) r p c rs last t ∧ rs.map measure = expected

theorem certify {n x y : Nat} {amounts : List Nat} {image : Bytes} {cost : Nat}
    {expected : List (Bool × Ledger)}
    (word : n < EVM.modulus) (fits : x + y ≤ supply)
    (words : amounts.all (fun a => a < EVM.modulus) = true)
    (bytes : image = init n) (payment : paid n = cost)
    (values : forecast ⟨x,y,n,0⟩ amounts = expected) :
    Checked n x y amounts image cost expected := by
  have sizes : ∀ a ∈ amounts, a < EVM.modulus := by
    intro a mem
    exact of_decide_eq_true ((List.all_eq_true.mp words) a mem)
  obtain ⟨r,p,c,rs,last,t,h,got⟩ := replay word fits sizes
  have launch := h.activation.deployed.toLaunch
  refine ⟨bytes,r,p,c,rs,last,t,?_,launch.payment.trans payment,h,got.trans values⟩
  rw [Anvil.address]
  exact launch

end FormalEVM.Flash.Allowance
