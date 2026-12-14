import FormalEVM.DSL.Exchange.Route.Gate

namespace FormalEVM.DSL.Exchange.Full.Route
open Liquidity
open Service (Answer)

variable {a : Ambient} {s t : State} {rs : List Answer} {caller : Nat} {static : Bool}
    {d : Order} {o : Service.Outcome}

theorem acceptedABI (v : d.Valid) :
    (Build.types d).length = d.args.length ∧
    ((Build.types d).zip d.args).all (fun (ty,n) => ty.fits n) = true := by
  cases he : d.recipient with
  | none =>
    simp [Build.types,Order.args,he,Ty.fits,v.amount,v.limit,v.ether,v.deadline,v.address]
  | some to =>
    simp [Build.types,Order.args,he,Ty.fits,v.amount,v.limit,v.ether,v.deadline,
      v.address,v.recipient to he]

theorem enter (v : d.Valid) :
    program.execute (.named d.name) a {sender := caller,args := d.args,read := s,static} rs =
      if a.value = 0 then run (ctx a s caller d static) (live rs)
        (Build.actions d) [.uint] [Build.value d.exact (Build.count d)]
      else done rs [] [] := by
  have gate := acceptedABI v
  rw [Build.mapped]
  simp [Build.entry,Service.Entry.execute,gate.1,gate.2,run_start]
  rfl

theorem factoryBlock (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (v : d.Valid) (market : d.market = .token) :
    Matches a s (run (ctx a s caller d static) (live rs)
        (Build.actions d) [.uint] [Build.value d.exact (Build.count d)])
      (ask s rs [] (factory s) registry [d.address] fun peer rest calls =>
        resolved a s caller peer d static rest calls) := by
  have key := (last (a := a) (s := s) (caller := caller) (static := static) (vs := []) d).now
  simp only [Build.actions,Build.count,market,beq_self_eq_true,ite_true,run_check,
    key,Option.isSome_some]
  apply Matches.ask pre
  · have target := h.metadata.factory
    unfold factory at *
    simp [Expr.output,Expr.eval,ctx,frame,Ambient.inject,Ty.fits,target]
  · simp [registry,wireArgs,Expr.output,key,Ty.fits,v.address]
  intro peer rest fit
  have ready : Ready a s caller d static [peer] (.response 0) peer :=
    ⟨ok,pre,h,sender,v,of_decide_eq_true fit,newest _ [] peer⟩
  dsimp only
  rw [run_check]
  exact gateBlock ready

theorem peerBlock (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (v : d.Valid) (market : d.market = .exchange) :
    Matches a s (run (ctx a s caller d static) (live rs)
        (Build.actions d) [.uint] [Build.value d.exact (Build.count d)])
      (if d.recipient = some a.self then stop s rs
       else resolved a s caller d.address d static rs []) := by
  have ready : Ready a s caller d static [] (Build.last d) d.address :=
    ⟨ok,pre,h,sender,v,v.address,last d⟩
  cases he : d.recipient with
  | none =>
    simp [Build.actions,Build.count,market,he]
    exact gateBlock ready
  | some to =>
    have ne : ((Expr.arg 4).ne Term.who).eval {ctx a s caller d static with responses := []} =
        some (if to = a.self then 0 else 1) := by
      simp [Expr.eval,ctx,frame,Order.args,he,Term.who,Ambient.inject]
    simp [Build.actions,Build.count,market,he,run_demand,ne]
    split
    · exact Matches.done pre _ _ _ _
    · exact gateBlock ready

/-- Covers eight service ABI methods. The token route performs factory
    lookup even if a later deadline or amount check fails. Nonpayable
    calls reject value before any lookup. -/
theorem admits_iff (ok : a.Valid) (pre : Ambient.Clean s)
    (h : Valid s) (sender : caller < 2^160) (valid : d.Valid) :
    program.admits (.named d.name) a {sender := caller,args := d.args,read := s,static} rs o t ↔
      quote a s caller d static rs = some (o,t) := by
  apply Matches.admits ok pre h sender _ o t
  rw [enter valid]
  unfold quote
  split
  · cases market : d.market
    · exact factoryBlock ok pre h sender valid market
    · exact peerBlock ok pre h sender valid market
  · exact Matches.done pre _ _ _ _

end FormalEVM.DSL.Exchange.Full.Route
