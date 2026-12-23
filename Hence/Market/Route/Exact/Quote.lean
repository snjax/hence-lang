import Hence.Market.Layout
import Hence.Market.Route.Exact.Reserve

namespace Hence.Market.Route.Costed
open World World.Execution
open Market.Exact (low)
open Liquidity (Live Origin)
set_option maxHeartbeats 900000
set_option maxRecDepth 35000

variable {o : Origin} {p : Process} {m : Bytes} {asset peer recipient : Address} {k : Kind}

/-- Exact-output swaps ask the second pool what ETH amount it requires. -/
def quote (j : State) (p : Process) (asset peer recipient : Address) :=
  let q := Peer.Quote.ready p peer [recipient.val]
  let args := Peer.quoteData (Pure.input p.env)
  let s := [peer.val,recipient.val]
  low j p (Peer.Quote.cost p.cpu.memory) <|
    if q.env.gas < StaticRead.fee q peer then some ⟨j,.exception,0,q.observations⟩
    else if q.journal.depth+1 > 1024 then Gate.rejected j (StaticRead.declined q peer s) 32
    else (run (StaticRead.entry q peer) (StaticRead.child q peer args)).bind fun a =>
      let fin := StaticRead.finish q peer args s a
      match PeerCall.result a.exit with
      | none => Gate.rejected j fin 32
      | some n => low j fin 27 (reserveOut j (PeerCall.proceed fin s) asset peer recipient n)

theorem quote_eq (h : Live o p o.source) (token : DSL.Exchange.token o.source = asset.val)
    (cpu : p.cpu = ⟨Layout.routeOutputPricing,[peer.val,recipient.val],m⟩) (mem : m.length ≤ 64)
    (cash : (snapshot p).balance < 2^256) (j : State) : eval j p = quote j p asset peer recipient := by
  let q := Peer.Quote.ready p peer [recipient.val]
  let args := Peer.quoteData (Pure.input p.env)
  let s := [peer.val,recipient.val]
  rw [Peer.Quote.checked (peer:=peer) (xs:=[recipient.val]) h.img
    (by rw [cpu]) (by rw [cpu]) (by simp)]
  unfold quote Peer.Quote.invoke low
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  apply Market.Exact.bind
  intro a ran
  cases ok : PeerCall.result a.exit with
  | none =>
    simp only [PeerCall.settle,ok]
    rfl
  | some n =>
    let fin := StaticRead.finish q peer args s a
    let back := PeerCall.proceed fin s
    obtain ⟨live,snap⟩ := inheritRead (q:=back) h rfl (StaticRead.ledger ran s)
    have size : back.cpu.memory.length = 64 := by
      have len : q.cpu.memory.length = 36 + (m.length-36) := by
        simp only [q,Peer.Quote.ready,next,cpu,List.length_append,Peer.quoteLength,List.length_drop]
      change (StaticRead.memory q a.exit).length = 64
      rw [StaticRead.memory_length (by omega),len]
      unfold EVM.words; omega
    simp only [PeerCall.settle,ok,Option.isSome_some,↓reduceIte]
    exact congrArg (low j fin 27) (reserveOut_eq (p:=back) (peer:=peer) (recipient:=recipient)
      live token rfl size (StaticRead.mload ok q peer args s) (snap.symm ▸ cash)
      (of_decide_eq_true (Wire.reply_fits (PeerCall.reply.mp ok))) j)

def resolve (j : State) (p : Process) (k : Kind) (asset peer recipient : Address) :=
  let d := snapshot p
  let g := validationCost k.exact
  if (k.order d.input).admissible (ambient d) peer.val then
    let q := Gate.back p (quotePC k.exact) [peer.val,recipient.val] g
    low j p g <| match k.exact with
      | .input => reserveIn j q asset peer recipient
      | .output => quote j q asset peer recipient
  else Gate.rejected j p (g+5)

theorem resolve_eq (h : Live o p o.source) (token : DSL.Exchange.token o.source = asset.val)
    (cpu : p.cpu = ⟨start k.exact,[peer.val,recipient.val],m⟩) (mem : m.length ≤ 64)
    (cash : (snapshot p).balance < 2^256) (j : State) :
    eval j p = resolve j p k asset peer recipient := by
  have path := validate (snapshot p) peer.val recipient.val m k
  unfold resolve
  dsimp only
  split at path
  next good =>
    rw [ite_eq_left good]
    unfold Gate.back
    rw [cpu]
    cases dir : k.exact with
    | input =>
      rw [dir] at path cpu
      exact Market.Exact.adv (path p h.img rfl cpu)
        (reserveIn_eq (peer:=peer) (recipient:=recipient) (h.step _ _) token rfl mem cash good.2.1 j)
    | output =>
      rw [dir] at path cpu
      exact Market.Exact.adv (path p h.img rfl cpu)
        (quote_eq (peer:=peer) (recipient:=recipient) (h.step _ _) token rfl mem cash j)
  next bad =>
    rw [ite_eq_right bad]
    exact reject h cpu path (by simp) j

end Hence.Market.Route.Costed
