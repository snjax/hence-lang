import FormalEVM.IR.Auto.ServiceEntry
import FormalEVM.IR.Auto.ServiceInteraction
import FormalEVM.IR.Auto.ServiceCharge
import FormalEVM.IR.Auto.ServicePayout
import FormalEVM.IR.Auto.ServiceRouteEntry
import FormalEVM.IR.Auto.ServiceRoutedPrice
import FormalEVM.IR.Auto.ServiceFind
import FormalEVM.IR.Auto.ServicePeerQuote
import FormalEVM.IR.Auto.ServicePeerCompletion
import FormalEVM.IR.Auto.ServiceCompletion
import FormalEVM.IR.Auto.ServiceLiquidityEntry
import FormalEVM.IR.Auto.ServiceLiquidityPay
import FormalEVM.IR.Auto.ServiceProportion
import FormalEVM.Market.SetupReplay

/-! Independent obligations for a recompiled Market. These are linked
    slices of execution, not the history theorem for the reference image.
    The compiler may propose any layout. All proofs use one witness and
    the exact same user-supplied source and deployment images. -/
namespace FormalEVM.Market.Replay
open IR IR.Auto DSL.Exchange.Full

structure Witness where
  plan : Bucket.Plan
  targets : ServiceReplay.Targets
  receiver : Nat
  gates : List ServiceReplay.Header
  readers : List ServiceReplay.Decoder
  quotes : List QuoteReplay.Route
  trades : List ServiceTrades.Route
  locks : ServiceReserve.Sites
  priceSites : ServicePriceInputs.Sites
  limits : ServicePriceLimits.Targets
  query : Nat
  reply : Nat
  priceExit : Nat
  perform : Nat
  transferGas : Nat
  tokenPaid : Nat
  sendEth : Nat
  collect : Nat
  ethPaid : Nat
  done : Nat
  hops : List ServiceRoutes.Hop
  find : Nat
  peerSites : ServiceRoutes.Sites
  settlements : ServiceRoutes.Settlements
  factoryGas : Nat
  peerQuote : Nat
  peerInput : Nat
  peerOutput : Nat
  adds : List ServiceLimits.Bound
  removes : List ServiceLimits.Bound
  acquireFirst : Nat
  payShares : Nat
  addReserve : ServiceReserve.Site
  removeReserve : ServiceReserve.Site
  removed : Nat
  addPriced : Nat
  issued : Nat
  removePriced : Nat
  refundShares : Nat
  issueName : String
  burnName : String

def Witness.names (w : Witness) : List String :=
  (GetterReplay.methods ++ UpdateReplay.methods).map (fun m => (Exchange.method m).name) ++
  w.quotes.map (·.name) ++ w.trades.map (·.name) ++ w.hops.map (·.reader.name) ++
  [w.issueName, w.burnName]

/-- Dispatch binds the target list to all parsed endpoints, in declaration
    order. Each endpoint must have exactly one role. Receive is separate. -/
def Witness.covered (w : Witness) : Prop :=
  w.names.Nodup ∧ w.names.Perm (w.targets.map Prod.fst)

instance (w : Witness) : Decidable w.covered := by unfold Witness.covered; infer_instance

abbrev Witness.reject (w : Witness) := GatedBucket.rejectPC w.plan

structure Stages (actions : List Nat) (boot body : EVM.Bytes) (base total : Nat) (w : Witness) : Prop where
  covered : w.covered
  entry : ServiceReplay.Entry actions imports boot body base total
  views : GetterReplay.Certificate actions body w.plan w.targets w.receiver w.gates w.readers
  updates : UpdateReplay.Certificate actions body w.plan w.targets w.receiver w.gates w.readers
  prices : ServiceQuotes.Execution actions imports body w.plan w.targets w.receiver
    w.gates w.readers w.quotes w.query w.reply w.priceExit
  direct : ServiceTrades.Execution actions imports body w.plan w.targets w.receiver
    w.gates w.trades w.query w.locks
  priceLimits : ServicePriceLimits.Certificate body w.query w.reject w.priceExit w.locks w.priceSites w.limits
  payout : ServicePayout.Certificate body w.query w.reject w.priceExit w.locks w.priceSites
    w.limits w.perform w.transferGas w.tokenPaid
  payEth : ServicePayEth.Certificate body w.query w.reject w.priceExit w.locks w.priceSites
    w.limits w.perform w.transferGas w.sendEth w.collect w.ethPaid
  routed : ServiceRoutes.Execution actions imports body w.plan w.targets w.receiver w.gates w.readers
    w.hops w.find w.peerSites w.query w.collect w.settlements
  factory : ServiceFind.Certificate body w.reject w.find w.factoryGas (w.peerSites .input).1 (w.peerSites .output).1
  peerQuote : ServicePeerQuote.Certificate body w.query w.reject (w.peerSites .output).2
    w.peerQuote (w.settlements .output).reserve
  routedPrice : ServiceRoutedPrice.Certificate body w.reject w.priceExit
    (w.settlements .input).reserve (w.settlements .output).reserve
    (w.settlements .input).price (w.settlements .output).price
  charge : ServiceCharge.Certificate body w.reject w.collect w.perform w.transferGas
  payment : ServicePeerPayment.Certificate body w.reject w.ethPaid
    ⟨(w.settlements .input).collected, w.peerInput⟩ ⟨(w.settlements .output).collected, w.peerOutput⟩
  completion : ServiceCompletion.Certificate actions imports body w.tokenPaid w.ethPaid w.done w.reply
  lpEntry : ServiceLiquidityEntry.Certificate actions imports body w.plan w.targets w.receiver
    w.gates w.readers w.acquireFirst w.addReserve.acquire w.removeReserve.acquire w.issueName w.burnName
  lpPrice : ServiceProportion.Certificate body w.query w.reject w.addReserve w.removeReserve
    w.addPriced w.removePriced
  lpPay : ServiceLiquidityPay.Certificate actions imports body w.reject w.perform w.transferGas
    w.refundShares w.payShares w.issued w.removed w.done w.reply
  liquidity : Market.Liquidity.Replay.Certificate actions body w.adds w.removes w.addPriced w.collect
    w.issued w.removePriced w.refundShares w.reject w.issueName w.burnName

def Required (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat) : Prop :=
  lp = DSL.LP.raw ∧ exchange = DSL.Exchange.raw ∧
  DSL.Source.Translation lp DSL.LP.program ∧
  DSL.Source.Translation exchange DSL.Exchange.program DSL.Exchange.imports ∧
  ∃ w, Stages actions boot body base total w

end FormalEVM.Market.Replay
