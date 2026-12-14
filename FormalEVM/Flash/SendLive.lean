import FormalEVM.Flash.OutboundLive

namespace FormalEVM.Flash.Loan
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 720000

variable {p : Process} {k : Token.Scope} {s t : DSL.State} {n due : Nat} {a : Address}

theorem sendLive (installed : image p = code) (asset : Asset k s p.journal)
    (pool : p.env.owner.val = 256) (rw : p.env.readOnly = false)
    (fits : n < EVM.modulus) (layout : Token.Move.Layout k 256 a.val)
    (child : V1.Child s "transfer" [a.val,n] t)
    (room : p.journal.depth + 1 ≤ 1024) (funded : 38000 ≤ p.env.gas) :
    ∃ r events, Sent k s p a n due r t events ∧
      p.env.gas ≤ ((send a n due).after p r).env.gas + 37141 := by
  let packet : V1.Packet := ⟨false,a,256,n,0⟩
  let c := send a n due
  let site : V1.Site := ⟨Site.send.pc,30,packet,[]⟩
  have wire : Pure.input (c.child p) = packet.input := rfl
  have decode : Token.Decodes .transfer (Pure.input (c.child p)) := by
    rw [wire]; exact packet.decodes fits
  have args : Token.arguments .transfer (Pure.input (c.child p)) = [a.val,n] := by
    rw [wire]; exact packet.amount_args fits
  have key : Token.arg (Pure.input (c.child p)) 4 = a.val := (List.cons.inj args).1
  have caller : (context p.journal (c.child p)).caller = 256 := pool
  have covers : Token.Covers k (Pure.input (c.child p)) (context p.journal (c.child p)) .transfer := by
    rw [Token.Covers,key,caller]
    exact layout
  have cert : site.Enabled k s p := by
    refine ⟨rfl,?_,asset.valid,asset.rep,fits,covers⟩
    change Token.External.Profile (p.journal.ledger.code 30)
    rw [asset.installed]
    exact Token.External.standard
  obtain ⟨cost,need,post,proof⟩ := cert.budget (t := t) pool rw child
  have bound : need ≤ 34500 := proof.limit
  have le := proof.le
  have enough : need ≤ (c.child p).gas :=
    Nat.le_trans bound (c.budgeted p 34500 (by omega))
  obtain ⟨r,ran,info⟩ := tokenRun c asset rfl (by
    intro m ok
    rw [Token.unambiguous ok decode]
    exact covers)
  have physical := info.physical
  rw [c.entry,localRun] at physical
  change observe _ site.target
    (EVM.Storage.run (p.journal.ledger.code site.target) site.packet.input
      (context p.journal (site.child p)) (c.child p).gas (project p.journal site.target)) =
      some r at physical
  rw [proof.run _ enough] at physical
  have answer := Option.some.inj physical
  have yes : c.Accepted r.exit := by
    rw [←answer]
    exact ⟨rfl,by change 32 ≤ (EVM.write 32 1).length; simp,
      fun _ => by change EVM.read 32 (EVM.write 32 1) = 1; decide⟩
  have kept : r.pending.ledger.code p.env.codeAt = code := by
    rw [info.isolated,c.entry]; exact installed
  obtain ⟨path,left⟩ := Outbound.live installed room ran kept yes 34500 (by
    rw [←answer]
    change (c.child p).gas ≤ (c.child p).gas - cost + 34500
    omega) (by omega)
  have checked : Checked c k s p r := ⟨info,yes,path⟩
  obtain ⟨u,events,sent⟩ := checked.sent asset pool rw fits
  have actual := ((DSL.Examples.Token.transfer_iff asset.valid.valid.1 (by decide)
    a.isLt fits).mp sent.dsl).2
  obtain ⟨logs,spec⟩ := child
  have expected := ((DSL.Examples.Token.transfer_iff (isStatic := false)
    (out := ⟨.success 1,logs⟩) asset.valid.valid.1 (by decide : 256 < 2^160)
    a.isLt fits).mp spec).2
  rw [←actual] at expected
  subst t
  exact ⟨r,events,sent,left⟩

end FormalEVM.Flash.Loan
