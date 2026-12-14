import amm.Programs
namespace AMM
open Dispatch (flag M)
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
variable (e : Frame) (s m : Store)

namespace V1
open ABI.V1
theorem read_name : invoke name e s m = .ok s [s 0] [] := by rfl
theorem read_symbol : invoke symbol e s m = .ok s [s 1] [] := by rfl
theorem read_decimals : invoke decimals e s m = .ok s [s 2] [] := by rfl
theorem read_totalSupply : invoke totalSupply e s m = .ok s [s 3] [] := by rfl
theorem read_tokenAddress : invoke tokenAddress e s m = .ok s [s 6] [] := by rfl
theorem read_factoryAddress : invoke factoryAddress e s m = .ok s [s 7] [] := by rfl

def balanceSlot (a : Nat) := e.hash2 4 a
def limitSlot (a b : Nat) := e.hash2 (e.hash2 5 a) b
theorem read_balanceOf : invoke balanceOf e s m =
    reject (e.d.load 4 >>> 160) (.ok s [s (balanceSlot e (e.d.load 4))] []) := by rfl

theorem read_allowance : invoke allowance e s m =
    reject (e.d.load 36 >>> 160) (reject (e.d.load 4 >>> 160)
      (.ok s [s (limitSlot e (e.d.load 4) (e.d.load 36))] [])) := by rfl

#print axioms read_allowance
end V1

namespace Pool
open ABI.Pool
theorem read_fee : invoke fee e s m = .ok s [s 2] [] := by rfl
theorem read_admin_fee : invoke admin_fee e s m = .ok s [s 3] [] := by rfl
theorem read_owner : invoke owner e s m = .ok s [s 4] [] := by rfl
theorem read_initial_A : invoke initial_A e s m = .ok s [s 6] [] := by rfl
theorem read_future_A : invoke future_A e s m = .ok s [s 7] [] := by rfl
theorem read_initial_A_time : invoke initial_A_time e s m = .ok s [s 8] [] := by rfl
theorem read_future_A_time : invoke future_A_time e s m = .ok s [s 9] [] := by rfl
theorem read_admin_actions_deadline : invoke admin_actions_deadline e s m = .ok s [s 10] [] := by rfl
theorem read_transfer_ownership_deadline : invoke transfer_ownership_deadline e s m = .ok s [s 11] [] := by rfl
theorem read_future_fee : invoke future_fee e s m = .ok s [s 12] [] := by rfl
theorem read_future_admin_fee : invoke future_admin_fee e s m = .ok s [s 13] [] := by rfl
theorem read_future_owner : invoke future_owner e s m = .ok s [s 14] [] := by rfl

def indexed (root : Nat) :=
  let i := e.d.load 4
  check (flag (i < 3)) (.ok s [s (add (e.hash1 root) i)] [])
theorem read_coins : invoke coins e s m = indexed e s 0 := by rfl
theorem read_balances : invoke balances e s m = indexed e s 1 := by rfl

#print axioms read_balances
end Pool
end AMM
