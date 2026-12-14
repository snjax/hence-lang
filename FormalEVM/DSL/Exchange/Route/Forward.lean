import FormalEVM.DSL.Exchange.Route.Paid

namespace FormalEVM.DSL.Exchange.Full.Route
open Liquidity
open Service (Answer)
open Trade (Eval)

abbrev ctx (a : Ambient) (s : State) (caller : Nat) (d : Order) (static : Bool) :=
  frame a s caller d.args static

structure Ready (a : Ambient) (s : State) (caller : Nat) (d : Order) (static : Bool)
    (vs : List Nat) (target : Expr) (peer : Nat) : Prop where
  ok : a.Valid
  pre : Ambient.Clean s
  state : Valid s
  sender : caller < 2^160
  valid : d.Valid
  peerFit : peer < 2^160
  address : Eval (ctx a s caller d static) vs target peer

variable {a : Ambient} {s : State} {rs : List Answer} {tr : Trace}
    {caller peer : Nat} {d : Order} {static : Bool} {vs : List Nat} {target : Expr}

theorem Ready.more (h : Ready a s caller d static vs target peer) (n : Nat) :
    Ready a s caller d static (vs ++ [n]) target peer :=
  {h with address := h.address.append [n]}

theorem Ready.to (h : Ready a s caller d static vs target peer) :
    d.recipient.getD caller < 2^160 := by
  cases he : d.recipient with
  | none => exact h.sender
  | some t => exact h.valid.recipient t he

theorem destination (d : Order) :
    Eval (ctx a s caller d static) vs (Build.destination d) (d.recipient.getD caller) := by
  intro tail
  cases he : d.recipient <;> simp [Build.destination,Trade.Build.buyer,Expr.eval,ctx,
    frame,Order.args,he]

theorem last (d : Order) :
    Eval (ctx a s caller d static) vs (Build.last d) d.address := by
  intro tail
  cases he : d.recipient <;> simp [Build.last,Expr.eval,ctx,frame,Order.args,he]

theorem forwardBlock {sold eth tokens : Expr} {x y z : Nat}
    (h : Ready a s caller d static vs target peer)
    (xf : x < 2^256) (yf : y < 2^256) (zf : z < 2^256)
    (hx : Eval (ctx a s caller d static) vs sold x)
    (hy : Eval (ctx a s caller d static) vs eth y)
    (hz : Eval (ctx a s caller d static) vs tokens z) :
    Matches a s (run (ctx a s caller d static) (live rs tr vs)
      (Build.forward d.exact vs.length target (Build.destination d) sold eth tokens)
      [.uint] [Build.returning d.exact vs.length sold])
      (forward a s caller peer d.exact x y z d.deadline (d.recipient.getD caller)
        static rs tr) := by
  unfold Build.forward forward
  apply Matches.ask h.pre (Trade.tokenAddress h.state)
  · have xv := hx.now
    unfold ctx frame at xv
    simp [transferFrom,wireArgs,Expr.output,Expr.eval,Term.who,ctx,frame,Ambient.inject,xv,
      Ty.fits,h.sender,h.ok.address,xf]
  intro b rest fit
  apply accepted h.pre
  intro yes
  refine paid h.pre ((h.more b).address.output (decide_eq_true h.peerFit) (by decide)) ?_
    ((hy.append [b]).output (decide_eq_true yf) (by decide)) ?_
  · have dest := destination (a := a) (s := s) (caller := caller) (static := static)
      (vs := vs ++ [b]) d
    have deadline : Eval (ctx a s caller d static) (vs ++ [b]) (.arg 3) d.deadline :=
      fun _ => rfl
    simp [swap,wireArgs,Expr.output,(hz.append [b]).now,deadline.now,dest.now,
      Ty.fits,zf,h.valid.deadline,h.to]
  intro n rem fit
  have nf : n < 2^256 := of_decide_eq_true fit
  have hn := newest (ctx a s caller d static) (vs ++ [b]) n
  simp only [List.length_append,List.length_singleton] at hn
  have hp : Eval (ctx a s caller d static) (vs ++ [b] ++ [n])
      (Build.returning d.exact vs.length sold) (if d.exact == .input then n else x) := by
    unfold Build.returning
    split
    · exact hn
    · exact (hx.append [b]).append [n]
  have ret : (if d.exact == .input then n else x) < 2^256 := by split <;> assumption
  exact Trade.buyLog _ false h.ok h.pre h.state h.sender xf yf ret
    ((hx.append [b]).append [n]) ((hy.append [b]).append [n]) hp

end FormalEVM.DSL.Exchange.Full.Route
