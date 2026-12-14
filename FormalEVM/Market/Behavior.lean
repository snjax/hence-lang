import FormalEVM.Market.BaseProgress
import FormalEVM.Market.Settlement
import FormalEVM.DSL.Exchange.Liquidity.Guard

namespace FormalEVM.Market
open World World.Execution
open DSL.Exchange.Full (program)
open DSL.Exchange.Full.Liquidity (addActive removeActive)
open FormalEVM.Token (arg)
set_option maxRecDepth 32000
set_option maxHeartbeats 450000

def liquidityGate (j : State) (f : Frame) (s : DSL.State) (deposit : Bool) : Bool :=
  let a := Exchange.ambient j f
  let i := Pure.input f
  if deposit then addActive a s (arg i 4) (arg i 36) (arg i 68)
  else removeActive a s (arg i 4) (arg i 36) (arg i 68) (arg i 100)

def directGate (j : State) (f : Frame) (k : Direct.Arm) :=
  (k.order (snapshot (start j f))).active (Exchange.ambient j f)

def routeGate (j : State) (f : Frame) (k : Route.Kind) :=
  (k.order (Pure.input f)).active (Exchange.ambient j f)

def NamedResult (live : LP.Scope) (j : State) (f : Frame) (s : DSL.State)
    (x : Operation) (xs : List Nat) : Prop :=
  let result := Settled (pool live j f s) f (.named x.endpoint.name) xs
  match x with
  | .base m => BaseAgreement live j f s m
  | .liquidity add => result (liquidityGate j f s add) Liquidity.Agrees (run j f)
  | .direct d e to => result (directGate j f (Direct.Named.arm d e to)) Direct.Agrees (run j f)
  | .routed k => result (routeGate j f k) Route.Agrees (run j f)

def Received (live : LP.Scope) (j : State) (f : Frame) (s : DSL.State) :=
  Settled (pool live j f s) f .empty [] (directGate j f .receive) Direct.Agrees (run j f)

/-- The cases correspond to the transient guard, pre-body failures, the
    payable receiver and the 34 named entry points. Every clause constrains
    the original frame, including unsuccessful low-gas executions. -/
inductive Conforms (live : LP.Scope) (j : State) (f : Frame) (s : DSL.State) : Prop where
  | locked (busy : Gate.locked j f.owner) (stop : run j f = some (Gate.refusal j f.gas))
  | denied (target : DSL.Service.Target) (xs : List Nat) (stop : Denied j f target xs)
      (spec : Rejects j f s target xs)
  | empty (free : j.ledger.state.transient f.owner 0 = 0) (zero : f.data = [])
      (routed : IR.ServiceRoute.route program (Pure.input f) = (.empty,[]))
      (receipt : Received live j f s)
  | named (free : j.ledger.state.transient f.owner 0 = 0) (x : Operation) (xs : List Nat)
      (input : Allowed f x xs) (receipt : NamedResult live j f s x xs)

variable {live : LP.Scope} {j : State} {f : Frame} {s : DSL.State} {a : Outcome}

theorem Conforms.advances (ok : Conforms live j f s) (h : Ready live j f s)
    (ran : run j f = some a) (keep : Bool) : Advances live j f s a keep := by
  cases ok with
  | locked _ stop => exact lockedAdvance stop h ran keep
  | denied _ _ stop _ => exact stop.advances h ran keep
  | empty _ _ routed receipt =>
    exact Settled.advances receipt directReceipt h ran routed keep
  | named _ x xs ask receipt =>
    unfold NamedResult at receipt
    dsimp only at receipt
    cases x with
    | base m => exact BaseAgreement.advances receipt h ran ask keep
    | liquidity add =>
      exact Settled.advances receipt liquidityReceipt h ran ask.named keep
    | direct d e to =>
      exact Settled.advances receipt directReceipt h ran ask.named keep
    | routed k =>
      exact Settled.advances receipt routeReceipt h ran ask.named keep

end FormalEVM.Market
