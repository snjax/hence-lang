-- Generated from the Fixed ABI, in declaration order.
import FormalEVM.EVM.Keccak

namespace FormalEVM.ThreePool
set_option maxRecDepth 64000
set_option maxHeartbeats 80000000

def signatures : List String := ["A()", "get_virtual_price()", "calc_token_amount(uint256[3],bool)", "add_liquidity(uint256[3],uint256)", "get_dy(int128,int128,uint256)", "get_dy_underlying(int128,int128,uint256)", "exchange(int128,int128,uint256,uint256)", "remove_liquidity(uint256,uint256[3])", "remove_liquidity_imbalance(uint256[3],uint256)", "calc_withdraw_one_coin(uint256,int128)", "remove_liquidity_one_coin(uint256,int128,uint256)", "ramp_A(uint256,uint256)", "stop_ramp_A()", "commit_new_fee(uint256,uint256)", "apply_new_fee()", "revert_new_parameters()", "commit_transfer_ownership(address)", "apply_transfer_ownership()", "revert_transfer_ownership()", "admin_balances(uint256)", "withdraw_admin_fees()", "donate_admin_fees()", "kill_me()", "unkill_me()", "coins(uint256)", "balances(uint256)", "fee()", "admin_fee()", "owner()", "initial_A()", "future_A()", "initial_A_time()", "future_A_time()", "admin_actions_deadline()", "transfer_ownership_deadline()", "future_fee()", "future_admin_fee()", "future_owner()"]

def tags : List Nat := [4098277840, 3145436032, 948166937, 1159057139, 1577927743, 119611127, 1039147300, 3971319461, 2681924108, 3425380311, 441254354, 1008041572, 1427793288, 1532630119, 1326644887, 577257723, 1799625280, 1780221358, 2264658323, 3806843492, 818233477, 1380727041, 3815344211, 809957746, 3328247383, 1224978641, 3721019203, 4276353017, 2376452955, 1409894682, 3031791533, 545326700, 335880840, 1079912696, 3768628614, 1483214091, 3816965218, 515952065]

theorem signatureTags : signatures.map EVM.methodID = tags := by decide +kernel

end FormalEVM.ThreePool
