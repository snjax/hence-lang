import Hence.Market.Layout
import Hence.Market.Route.Reserve
import Hence.Market.Route.Guard
import Hence.Market.PeerQuote

namespace Hence.Market.Route
open World World.Execution
open DSL.Exchange.Full.Liquidity (Trace ask)
open DSL.Exchange.Full.Route (resolved priced peerPrice)
open Liquidity (Live Origin Observed Bound)
open Peer (word)
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000

variable {o : Origin} {p q : Process} {tr : Trace} {k : Kind} {peer recipient : Address} {m : Bytes}

theorem inheritRead (h : Live o p o.source)
    (env : q.env = {p.env with gas := q.env.gas})
    (kept : q.journal.ledger = p.journal.ledger) :
    Live o q o.source ∧ snapshot q = snapshot p := by
  refine ⟨⟨?_,?_,?_,?_,?_,h.rep.same ?_,h.valid⟩,?_⟩
  · unfold image; rw [env,kept]; exact h.img
  · rw [env]; exact h.same
  · rw [env]; exact h.direct
  · rw [env]; exact h.rw
  · unfold Gate.locked; rw [env,kept]; exact h.busy
  · unfold Liquidity.localState project; rw [env,kept]
  · unfold snapshot; rw [env,kept]; rfl

theorem quoteOutput (h : Live o p o.source)
    (cpu : p.cpu = ⟨Layout.routeOutputPricing,[peer.val,recipient.val],m⟩) (mem : m.length ≤ 64)
    (cash : (snapshot p).balance < 2^256) (side : k.exact = .output)
    (addr : (k.order (snapshot p).input).recipient.getD (snapshot p).caller = recipient.val) :
    Checks o p tr (fun rs => ask o.source rs tr peer.val peerPrice [word (snapshot p).input 4]
      (priced (ambient (snapshot p)) o.source (snapshot p).caller peer.val
        (k.order (snapshot p).input) false)) := by
  let q := Peer.Quote.ready p peer [recipient.val]
  let args := Peer.quoteData (Pure.input p.env)
  let s := [peer.val,recipient.val]
  have bound : Bound o q (Peer.quoteRequest p peer) (StaticRead.child q peer args) :=
    ⟨h.same,h.rw,Request.quote q peer⟩
  unfold Checks
  rw [Peer.Quote.checked (peer:=peer) (xs:=[recipient.val]) h.img
    (by rw [cpu]) (by rw [cpu]) (by simp)]
  split
  · exact .fault
  unfold Peer.Quote.invoke
  split
  · exact .fault
  split
  · next depth =>
      have seen : Observed o (Peer.quoteRequest p peer) (.abi .reverted) [] :=
        Observed.refused bound (.inl depth)
      apply Handles.answered (q:=StaticRead.declined q peer s) seen (List.append_nil _).symm
      exact Handles.rejected (gas:=32) rfl
  cases ran : run (StaticRead.entry (Peer.Quote.ready p peer [recipient.val]) peer)
      (StaticRead.child (Peer.Quote.ready p peer [recipient.val]) peer
        (Peer.quoteData (Pure.input p.env))) with
  | none => exact .missing bound ran
  | some a =>
    let fin := StaticRead.finish q peer args s a
    let back := PeerCall.proceed fin s
    have seen : Observed o (Peer.quoteRequest p peer) (.abi (Wire.decode .uint a.exit).reply)
        (⟨.staticCall,StaticRead.child q peer args,a.exit,a.gasLeft⟩ :: a.observed) :=
      Observed.launched bound ran
    apply Handles.unsigned (q:=fin) (eth:=0) (target:=peer.val) (sig:=peerPrice)
      (args:=[word (snapshot p).input 4]) rfl s
      (priced (ambient (snapshot p)) o.source (snapshot p).caller peer.val
        (k.order (snapshot p).input) false) seen rfl
    intro n ok
    obtain ⟨live,snap⟩ := inheritRead (q:=back) h rfl (StaticRead.ledger ran s)
    have size : back.cpu.memory.length = 64 := by
      have len : q.cpu.memory.length = 36 + (m.length-36) := by
        simp only [q,Peer.Quote.ready,next,cpu,List.length_append,Peer.quoteLength,List.length_drop]
      change (StaticRead.memory q a.exit).length = 64
      rw [StaticRead.memory_length (by omega),len]
      unfold EVM.words; omega
    let trace := tr ++ [.call (Peer.quoteRequest p peer) (.abi (.returned n))]
    have proof := reserveOutput (p:=back) (peer:=peer) (recipient:=recipient) (tr:=trace)
      live rfl size (StaticRead.mload ok q peer args s) (snap.symm ▸ cash)
      (of_decide_eq_true (Wire.reply_fits (PeerCall.reply.mp ok))) side (snap.symm ▸ addr)
    rw [snap] at proof
    exact proof

theorem resolve (h : Live o p o.source)
    (cpu : p.cpu = ⟨start k.exact,[peer.val,recipient.val],m⟩) (mem : m.length ≤ 64)
    (cash : (snapshot p).balance < 2^256)
    (addr : (k.order (snapshot p).input).recipient.getD (snapshot p).caller = recipient.val) :
    Checks o p tr (fun rs => resolved (ambient (snapshot p)) o.source (snapshot p).caller peer.val
      (k.order (snapshot p).input) false rs tr) := by
  have path := validate (snapshot p) peer.val recipient.val m k
  unfold resolved
  split at path
  next good =>
    simp only [good,↓reduceIte]
    have side : (k.order (snapshot p).input).exact = k.exact := rfl
    rw [side]
    cases dir : k.exact with
    | input =>
      rw [dir] at path cpu
      refine Checks.follow h cpu path ?_
      exact reserveInput (tr:=tr) (peer:=peer) (recipient:=recipient) (h.step _ _) rfl mem cash
        good.2.1 dir addr
    | output =>
      rw [dir] at path cpu
      refine Checks.follow h cpu path ?_
      exact quoteOutput (tr:=tr) (peer:=peer) (recipient:=recipient) (h.step _ _) rfl mem cash dir addr
  next bad =>
    refine Checks.deny h cpu path (by simp) ?_
    rw [ite_eq_right bad]; rfl

end Hence.Market.Route
