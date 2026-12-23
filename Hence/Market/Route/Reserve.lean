import Hence.Market.Layout
import Hence.Market.Route.Pricing

namespace Hence.Market.Route
open World World.Execution
open DSL.Exchange.Full.Liquidity (Trace Verdict ask balanceOf)
open DSL.Exchange.Full.Route (priced)
open Liquidity (Live Model Origin Bound Observed)
open Peer (word)
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000

variable {o : Origin} {tr : Trace} {p : Process} {k : Kind} {peer recipient : Address}
  {x ret n : Nat} {xs : List Nat} {m : Bytes}

theorem fetch (h : Live o p o.source) (cpu : p.cpu = ⟨Layout.query,x::ret::xs,m⟩)
    (mem : m.length ≤ 64) (width : xs.length ≤ 1016) (valid : ret ∈ EVM.jumpdests code)
    (cont : Nat → List DSL.Service.Answer → Trace → Verdict)
    (tail : ∀ (q : Process) (r : Nat), Live o q o.source → snapshot q = snapshot p →
      q.cpu = ⟨ret,x::xs,q.cpu.memory⟩ → q.cpu.memory.length = 64 →
      EVM.read 32 q.cpu.memory = r → r < 2^256 →
      let steps := tr ++ [.call (.abi (DSL.Exchange.token o.source) 0 balanceOf
        [p.env.owner.val] .abi .closed) (.abi (.returned r))]
      Checks o q steps (fun rs => cont r rs steps)) :
    Checks o p tr (fun rs => ask o.source rs tr (DSL.Exchange.token o.source)
      balanceOf [p.env.owner.val] cont) := by
  let asset : Address := ⟨DSL.Exchange.token o.source,h.valid.metadata.token⟩
  have slot : (project p.journal p.env.owner).current 0 = asset.val := h.rep.token
  have bound : Bound o p (Request.read asset p.env.owner) (Query.child p asset) :=
    ⟨h.same,h.rw,Request.balance p asset⟩
  unfold Checks
  rw [Query.checked h.img (by rw [cpu]) (x:=x) (by rw [cpu]) slot width valid]
  split
  · exact .fault
  unfold Query.invoke
  dsimp only
  split
  · exact .fault
  split
  · next depth =>
      have seen : Observed o (Request.read asset p.env.owner) (.abi .reverted) [] :=
        Observed.refused bound (.inl depth)
      apply Handles.answered (q:=StaticRead.declined (Query.ready p) asset (x::ret::xs))
        seen (List.append_nil _).symm
      exact .rejected rfl
  cases ran : run (Query.entry p asset) (Query.child p asset) with
  | none => exact .missing bound ran
  | some a =>
    let fin := Query.finish p asset x ret xs a
    have seen : Observed o (Request.read asset p.env.owner) (.abi (Wire.decode .uint a.exit).reply)
        (⟨.staticCall,Query.child p asset,a.exit,a.gasLeft⟩ :: a.observed) :=
      Observed.launched bound ran
    apply Handles.answered (q:=fin) seen rfl
    simp only [Option.bind_some,Gate.settle]
    cases ok : PeerCall.result a.exit with
    | none =>
      refine Handles.rejected (p:=fin) (gas:=32) ?_
      cases eq : (Wire.decode .uint a.exit).reply
      · rfl
      · rfl
      · have eq' := PeerCall.reply.mpr eq
        rw [ok] at eq'
        contradiction
    | some r =>
      simp only [Option.isSome_some,↓reduceIte]
      split
      · exact .fault
      have ans := PeerCall.reply.mp ok
      have fit := Wire.reply_fits ans
      simp only [ans,ask,balanceOf,fit,↓reduceIte]
      let q := Query.back p asset x ret xs a
      have kept := Query.preserved ran ok x ret xs
      have live : Live o q o.source :=
        ⟨kept.image.trans h.img,h.same,h.direct,h.rw,kept.locked.mpr h.busy,
          h.rep.same kept.storage,h.valid⟩
      have snap : snapshot q = snapshot p := by
        unfold snapshot
        rw [show q.journal.ledger = p.journal.ledger from kept.ledger]
        rfl
      exact tail q r live snap rfl (kept.size (by rw [cpu]; exact mem)) kept.mload
        (of_decide_eq_true fit)

theorem reserveInput (h : Live o p o.source)
    (cpu : p.cpu = ⟨Layout.routeInputPricing,[peer.val,recipient.val],m⟩) (mem : m.length ≤ 64)
    (cash : (snapshot p).balance < 2^256) (positive : 0 < word (snapshot p).input 4)
    (side : k.exact = .input)
    (addr : (k.order (snapshot p).input).recipient.getD (snapshot p).caller = recipient.val) :
    Checks o p tr (fun rs => priced (ambient (snapshot p)) o.source (snapshot p).caller peer.val
      (k.order (snapshot p).input) false (word (snapshot p).input 4) rs tr) := by
  have path : ReadPath code (snapshot p) ⟨Layout.routeInputPricing,[peer.val,recipient.val],m⟩ 17
      ⟨Layout.query,[peer.val,Layout.riReserve,recipient.val],m⟩ :=
    plain fun e s _ => Paths.queryInput _ _ _ _ _ _
  refine Checks.follow h cpu path ?_
  unfold priced
  refine fetch (h.step _ _) (x:=peer.val) (xs:=[recipient.val]) (ret:=Layout.riReserve) rfl mem
    (by simp) (by rw [destinations]; decide) _ ?_
  intro q r live snap cpu' size load fit
  change snapshot q = snapshot p at snap
  have proof := priceInput (tr:=tr ++ [.call (.abi (DSL.Exchange.token o.source) 0 balanceOf
    [p.env.owner.val] .abi .closed) (.abi (.returned r))]) (k:=k) (peer:=peer)
    (recipient:=recipient) live cpu' size load fit (snap.symm ▸ cash) (snap.symm ▸ positive)
    side (snap.symm ▸ addr)
  rw [snap] at proof
  exact proof

theorem reserveOutput (h : Live o p o.source)
    (cpu : p.cpu = ⟨Layout.Path.queryOutput.start,[peer.val,recipient.val],m⟩) (mem : m.length = 64)
    (load : EVM.read 32 m = n)
    (cash : (snapshot p).balance < 2^256) (fit : n < 2^256)
    (side : k.exact = .output)
    (addr : (k.order (snapshot p).input).recipient.getD (snapshot p).caller = recipient.val) :
    Checks o p tr (fun rs => priced (ambient (snapshot p)) o.source (snapshot p).caller peer.val
      (k.order (snapshot p).input) false n rs tr) := by
  have path : ReadPath code (snapshot p) ⟨Layout.Path.queryOutput.start,[peer.val,recipient.val],m⟩ 22
      ⟨Layout.query,[n,Layout.roReserve,peer.val,recipient.val],m⟩ := by
    refine plain fun e s _ => ?_
    have ready := Paths.queryOutput (snapshot p).input e s peer.val recipient.val m (by omega)
    rw [List.drop_zero,load] at ready
    exact ready
  refine Checks.follow h cpu path ?_
  unfold priced
  refine fetch (h.step _ _) (x:=n) (xs:=[peer.val,recipient.val]) (ret:=Layout.roReserve) rfl (by omega)
    (by simp) (by rw [destinations]; decide) _ ?_
  intro q r live snap cpu' size load' reserve
  change snapshot q = snapshot p at snap
  have proof := priceOutput (tr:=tr ++ [.call (.abi (DSL.Exchange.token o.source) 0 balanceOf
    [p.env.owner.val] .abi .closed) (.abi (.returned r))]) (k:=k) (peer:=peer)
    (recipient:=recipient) live cpu' size load' reserve (snap.symm ▸ cash) fit side (snap.symm ▸ addr)
  rw [snap] at proof
  exact proof

end Hence.Market.Route
