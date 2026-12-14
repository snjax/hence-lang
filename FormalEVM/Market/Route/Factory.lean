import FormalEVM.Market.Route.Quote
import FormalEVM.Market.Route.Entry

namespace FormalEVM.Market.Route
open World World.Execution
open DSL.Exchange.Full.Liquidity (Trace ask registry)
open DSL.Exchange.Full.Route (resolved)
open Liquidity (Live Origin Observed Bound)
open Exchange
set_option maxHeartbeats 1000000
set_option maxRecDepth 32000

variable {o : Origin} {p : Process} {k : Kind} {asset recipient : Address}

theorem factory (h : Live o p o.source)
    (cpu : p.cpu = ⟨1445,[asset.val,start k.exact,recipient.val],[]⟩)
    (cash : (snapshot p).balance < 2^256)
    (addr : (k.order (snapshot p).input).recipient.getD (snapshot p).caller = recipient.val) :
    Checks o p [] (fun rs => ask o.source rs [] (DSL.Exchange.factory o.source)
      registry [asset.val] fun peer rest steps => resolved (ambient (snapshot p))
        o.source (snapshot p).caller peer (k.order (snapshot p).input) false rest steps) := by
  let target : Address := ⟨DSL.Exchange.factory o.source,h.valid.metadata.factory⟩
  let q := Find.ready p asset (start k.exact) [recipient.val]
  let args := Factory.query asset
  let s := [start k.exact,recipient.val]
  have good : start k.exact ∈ EVM.jumpdests code := by
    rw [destinations]
    cases k.exact <;> decide
  have slot : (project p.journal p.env.owner).current Find.slot = target.val := h.rep.factory
  have bound : Bound o p (Factory.request target asset) (StaticRead.child q target args) :=
    ⟨h.same,h.rw,Request.find p target asset (start k.exact) [recipient.val]⟩
  unfold Checks
  rw [Find.checked (asset:=asset) (xs:=[recipient.val]) h.img
    (by rw [cpu]) (by rw [cpu]) slot (by simp) good]
  split
  · exact .fault
  unfold Find.invoke
  split
  · exact .fault
  split
  · next depth =>
      have seen : Observed o (Factory.request target asset) (.abi .reverted) [] :=
        Observed.refused bound (.inl depth)
      apply Handles.answered (q:=StaticRead.declined q target s) seen (List.append_nil _).symm
      exact .rejected rfl
  cases ran : run (StaticRead.entry (Find.ready p asset (start k.exact) [recipient.val]) target)
      (StaticRead.child (Find.ready p asset (start k.exact) [recipient.val]) target
        (Factory.query asset)) with
  | none => exact .missing bound ran
  | some a =>
    let fin := StaticRead.finish q target args s a
    have seen : Observed o (Factory.request target asset) (.abi (Wire.decode .address a.exit).reply)
        (⟨.staticCall,StaticRead.child q target args,a.exit,a.gasLeft⟩ :: a.observed) :=
      Observed.launched bound ran
    apply Handles.answered (q:=fin) seen rfl
    simp only [Option.bind_some,Find.settle,StaticRead.answer]
    cases dec : Wire.decode .address a.exit with
    | value x =>
      have ans : (Wire.decode .address a.exit).reply = .returned x := by rw [dec]; rfl
      have fits := Wire.reply_fits ans
      let peer : Address := ⟨x,of_decide_eq_true fits⟩
      simp only [StaticRead.value,Gate.settle,↓reduceIte]
      split
      · exact .fault
      let back := Gate.back fin (start k.exact) [x,recipient.val] 65
      have kept : q.journal.ledger = p.journal.ledger := by
        have warm := congrArg Calls.Journal.ledger (patch_project p.journal p.env.owner)
        exact warm
      obtain ⟨live,snap⟩ := inheritRead (q:=back) h rfl ((StaticRead.ledger ran s).trans kept)
      have size : back.cpu.memory.length = 64 := by
        have len : q.cpu.memory.length = 36 := by
          simp [q,Find.ready,applyStorage,Find.payload,cpu]
        change (StaticRead.memory q a.exit).length = 64
        rw [StaticRead.memory_length (by omega),len]
        rfl
      let log : Trace := [.call (Factory.request target asset) (.abi (.returned x))]
      have proof := resolve (p:=back) (peer:=peer) (recipient:=recipient) (tr:=log) (k:=k)
        live rfl (Nat.le_of_eq size) (snap.symm ▸ cash) (snap.symm ▸ addr)
      rw [snap] at proof
      simp only [Wire.Decoded.reply,ask,registry,fits,↓reduceIte]
      exact proof
    | _ => exact Handles.rejected (p:=fin) (gas:=StaticRead.addressCost a.exit) rfl

def recipientOf (k : Kind) (d : Snapshot) := (k.order d.input).recipient.getD d.caller

private theorem layout (k : Kind) (target addr self : Nat) :
    let place := fun a r => if k.market = .token then EVM.Frame.mk 1445 [a,start k.exact,r] []
      else ⟨start k.exact,[a,r],[]⟩
    (if k.transfer then place target addr else place addr self) =
      place (if k.transfer then target else addr)
        ((if k.transfer then some addr else none).getD self) := by
  obtain ⟨m,e,t⟩ := k
  cases t <;> rfl

theorem shape (k : Kind) (d : Snapshot) :
    k.body d = if k.market = .token then
      ⟨1445,[(k.order d.input).address,start k.exact,recipientOf k d],[]⟩
    else ⟨start k.exact,[(k.order d.input).address,recipientOf k d],[]⟩ :=
  layout k (Peer.word d.input 164) (Peer.word d.input 132) d.caller

theorem body (h : Live o p o.source)
    (cpu : p.cpu = k.body (snapshot p)) (ready : k.Ready (snapshot p))
    (cash : (snapshot p).balance < 2^256) :
    Checks o p [] (DSL.Exchange.Full.Route.quote (ambient (snapshot p)) o.source (snapshot p).caller
      (k.order (snapshot p).input) false) := by
  have active := ready.2
  simp only [DSL.Exchange.Full.Route.Order.active,decide_eq_true_eq] at active
  let d := snapshot p
  have fit : recipientOf k d < 2^160 := by
    unfold recipientOf
    cases rr : (k.order d.input).recipient with
    | some x => exact ready.1.2.recipient x rr
    | none => exact p.env.sender.isLt
  let asset : Address := ⟨(k.order d.input).address,ready.1.2.address⟩
  let toAddr : Address := ⟨recipientOf k d,fit⟩
  rw [shape] at cpu
  have sel : (k.order (snapshot p).input).market = k.market := rfl
  unfold DSL.Exchange.Full.Route.quote
  simp only [active.1,sel,↓reduceIte]
  cases rule : k.market with
  | token =>
    rw [ite_eq_left rule] at cpu
    exact factory (asset:=asset) (recipient:=toAddr) (k:=k) h cpu cash rfl
  | exchange =>
    rw [ite_eq_right (by rw [rule]; decide)] at cpu
    have addr := active.2.resolve_left (by rw [sel,rule]; decide)
    simp only [addr,↓reduceIte]
    exact resolve (k:=k) (peer:=asset) (recipient:=toAddr) h cpu (by decide) cash rfl

end FormalEVM.Market.Route
