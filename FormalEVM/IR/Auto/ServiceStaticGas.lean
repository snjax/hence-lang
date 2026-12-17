import FormalEVM.IR.Auto.ServiceReadBudget
import FormalEVM.IR.Auto.ServicePeerGas
import FormalEVM.IR.Auto.ServiceRouteResolution
import FormalEVM.IR.Auto.ServiceRoutePrice

/-! Backward funding for a static read followed by an arbitrary continuation.
    The factory and quote peer have independent optional budgets. Additional
    conditions on the observed result pass through to the continuation only
    when that continuation was actually entered. -/
namespace FormalEVM.IR.Auto.ServiceStaticGas
open EVM World.Execution ServiceSwapGas
open World hiding Bytes
open FrameProof.Remote
open ServiceQuotes (ChildBudget)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

variable {c : Limits} {b : ChildBudget} {j : State} {p q : Process} {t target asset : Address}
  {tail fee cap gas ret : Nat} {args : Bytes} {xs : List Nat} {k : StaticWord.Continuation}
  {P : Option Outcome → Prop} {result : Option Outcome}

theorem quoteFee (m : Bytes) : Market.Peer.Quote.cost m ≤ 45 := by
  simp only [Market.Peer.Quote.cost,Market.Peer.headFee,Market.Peer.storeFee,Market.Peer.header,
    List.length_append,write_length,EVM.expand,show (32=0)=False by decide,↓reduceIte,memCost,
    words,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMul,Nat.reducePow]
  omega

def outputBudget (b : ChildBudget) (tail : Nat) := 45 + budget b tail

variable {query reject exit : Nat} {ends : ServiceRoutes.Settlements}
  {peer to : Address} {cont : ServiceRoutePrice.Continue}

/-- The suffix can use its own token limits and a separate budget for
    the eventual payment to the peer. No address inequality is required. -/
theorem underOutput (known : c.bounded → b.isSome)
    (next : ∀ q x, let r := ServiceRoutePrice.fromPeer j query reject exit ends t peer to cont q x
      P r → Funded c t q tail r) :
    let result := ServiceRoutePrice.output j p query reject exit gas ends t peer to cont
    P result → Metered b peer result → Funded c t p (outputBudget b tail) result := by
  refine fundedPrefix (P:=P) (j:=j) (p:=p) (q:=ServicePeerQuote.ready p gas peer to)
    (target:=peer) (underInvoke (P:=P) (j:=j) (args:=Market.Peer.quoteData (Pure.input p.env))
      (xs:=[peer.val,to.val]) (k:=ServiceRoutePrice.fromPeer j query reject exit ends t peer to cont)
      known next) rfl rfl rfl (quoteFee p.cpu.memory)

theorem output (known : c.bounded → b.isSome)
    (next : ∀ q x, Funded c t q tail (ServiceRoutePrice.fromPeer j query reject exit ends t peer to cont q x))
    (meter : Metered b peer (ServiceRoutePrice.output j p query reject exit gas ends t peer to cont)) :
    Funded c t p (outputBudget b tail) (ServiceRoutePrice.output j p query reject exit gas ends t peer to cont) :=
  underOutput (P:=fun _ => True) known (fun q x _ => next q x) trivial meter

end FormalEVM.IR.Auto.ServiceStaticGas
