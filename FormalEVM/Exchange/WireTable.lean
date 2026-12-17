import FormalEVM.Exchange.Code
import FormalEVM.IR.StaticABI

namespace FormalEVM.Exchange
open EVM IR
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

inductive Method where
  | totalSupply
  | balanceOf
  | allowance
  | transfer
  | approve
  | transferFrom
  | setup
  | factoryAddress
  | tokenAddress
  | name
  | symbol
  | decimals
  | getEthToTokenInputPrice
  | getEthToTokenOutputPrice
  | getTokenToEthInputPrice
  | getTokenToEthOutputPrice
  deriving DecidableEq, Repr

def rows : List Method := [.totalSupply, .balanceOf, .allowance, .transfer, .approve, .transferFrom, .setup, .factoryAddress, .tokenAddress, .name, .symbol, .decimals, .getEthToTokenInputPrice, .getEthToTokenOutputPrice, .getTokenToEthInputPrice, .getTokenToEthOutputPrice]

def index : Method → Nat
  | .totalSupply => 0
  | .balanceOf => 1
  | .allowance => 2
  | .transfer => 3
  | .approve => 4
  | .transferFrom => 5
  | .setup => 6
  | .factoryAddress => 7
  | .tokenAddress => 8
  | .name => 9
  | .symbol => 10
  | .decimals => 11
  | .getEthToTokenInputPrice => 12
  | .getEthToTokenOutputPrice => 13
  | .getTokenToEthInputPrice => 14
  | .getTokenToEthOutputPrice => 15

def entry : Method → Bucket.Method
  | .totalSupply => ⟨0x18160ddd,306⟩
  | .balanceOf => ⟨0x70a08231,319⟩
  | .allowance => ⟨0xdd62ed3e,348⟩
  | .transfer => ⟨0xa9059cbb,514⟩
  | .approve => ⟨0x095ea7b3,396⟩
  | .transferFrom => ⟨0x23b872dd,479⟩
  | .setup => ⟨0x66d38203,659⟩
  | .factoryAddress => ⟨0x966dae0e,705⟩
  | .tokenAddress => ⟨0x9d76ea58,721⟩
  | .name => ⟨0x06fdde03,733⟩
  | .symbol => ⟨0x95d89b41,762⟩
  | .decimals => ⟨0x313ce567,787⟩
  | .getEthToTokenInputPrice => ⟨0xcd7724c3,804⟩
  | .getEthToTokenOutputPrice => ⟨0x59e94862,830⟩
  | .getTokenToEthInputPrice => ⟨0x95b68fe7,856⟩
  | .getTokenToEthOutputPrice => ⟨0x2640f62c,882⟩

def plan : Bucket.Plan := ⟨.divisor 28,rows.map entry,none,.indexed⟩

-- Check the router once per ABI and byte image, independently of method bodies.
def wireRow : Method → String × Nat
  | .totalSupply => ("totalSupply()", 4)
  | .balanceOf => ("balanceOf(address)", 36)
  | .allowance => ("allowance(address,address)", 68)
  | .transfer => ("transfer(address,uint256)", 68)
  | .approve => ("approve(address,uint256)", 68)
  | .transferFrom => ("transferFrom(address,address,uint256)", 100)
  | .setup => ("setup(address)", 36)
  | .factoryAddress => ("factoryAddress()", 4)
  | .tokenAddress => ("tokenAddress()", 4)
  | .name => ("name()", 4)
  | .symbol => ("symbol()", 4)
  | .decimals => ("decimals()", 4)
  | .getEthToTokenInputPrice => ("getEthToTokenInputPrice(uint256)", 36)
  | .getEthToTokenOutputPrice => ("getEthToTokenOutputPrice(uint256)", 36)
  | .getTokenToEthInputPrice => ("getTokenToEthInputPrice(uint256)", 36)
  | .getTokenToEthOutputPrice => ("getTokenToEthOutputPrice(uint256)", 36)

theorem checked : Bucket.check code plan = true := by decide +kernel

def routerFor (method : Method → DSL.Method)
    (linked : ∀ m, ((method m).toSignature.canonical, StaticABI.size (method m)) = wireRow m) :
    StaticABI.Table Method code where
  rows := rows
  entry := entry
  method := method
  plan := plan
  complete := by intro m; cases m <;> decide
  contents := rfl
  injective := by intro m n; cases m <;> cases n <;> decide
  selectors := by
    intro m
    rw [show (method m).toSignature.canonical = (wireRow m).1 from congrArg Prod.fst (linked m)]
    cases m <;> decide +kernel
  checked := checked
  bounded := by decide +kernel
  closed := rfl
  reject := by decide +kernel
  gates := by
    intro m
    rw [show StaticABI.size (method m) = (wireRow m).2 from congrArg Prod.snd (linked m)]
    cases m <;> decide +kernel

end FormalEVM.Exchange
