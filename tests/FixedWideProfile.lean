import FormalEVM.DSL.Fixed.Contract
open FormalEVM DSL.Fixed DSL.Fixed.Concise

-- Public telemetry fixture. Each channel accepts a new sample independently.
contract FixedWideProfile (s, _msg) {
  state bids, asks, trades, volume, spread, depth : Nat
  state deposits, withdrawals, loans, repayments, fees, rewards : Nat

  view bids() : uint256 => s.bids
  external setBids(n : uint256) => update s { bids = n }
  view asks() : uint256 => s.asks
  external setAsks(n : uint256) => update s { asks = n }
  view trades() : uint256 => s.trades
  external setTrades(n : uint256) => update s { trades = n }
  view volume() : uint256 => s.volume
  external setVolume(n : uint256) => update s { volume = n }
  view spread() : uint256 => s.spread
  external setSpread(n : uint256) => update s { spread = n }
  view depth() : uint256 => s.depth
  external setDepth(n : uint256) => update s { depth = n }

  view deposits() : uint256 => s.deposits
  external setDeposits(n : uint256) => update s { deposits = n }
  view withdrawals() : uint256 => s.withdrawals
  external setWithdrawals(n : uint256) => update s { withdrawals = n }
  view loans() : uint256 => s.loans
  external setLoans(n : uint256) => update s { loans = n }
  view repayments() : uint256 => s.repayments
  external setRepayments(n : uint256) => update s { repayments = n }
  view fees() : uint256 => s.fees
  external setFees(n : uint256) => update s { fees = n }
  view rewards() : uint256 => s.rewards
  external setRewards(n : uint256) => update s { rewards = n }
}
