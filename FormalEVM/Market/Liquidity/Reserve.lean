import FormalEVM.Market.Liquidity.Asked
import FormalEVM.Market.Liquidity.Locked

namespace FormalEVM.Market.Liquidity
open World World.Execution
open DSL.Exchange.Full.Liquidity (Trace balanceOf registry)
open DSL.Exchange (token factory)
set_option maxHeartbeats 700000
set_option maxRecDepth 48000

variable {o : Origin} {p : Process} {ret shares : Nat} {k : Continue}

def supplyCall (o : Origin) (p : Process) (k : Continue) : Model :=
  asked o (token o.source) balanceOf [p.env.owner.val] k

theorem queryReceipt (h : Live o p o.source) (ret shares : Nat)
    (k : Continue)
    (cont : ∀ q : Process, Live o q o.source → q.env = {p.env with gas := q.env.gas} →
      cash q = cash p → q.cpu = ⟨ret,[shares],q.cpu.memory⟩ → q.cpu.memory.length = 64 →
      ∀ n, EVM.read 32 q.cpu.memory = n → ∀ tr, Checks o q tr (k n tr)) :
    Handles o p.observations [] (supplyCall o p k)
      (readReserve o.entry p ⟨token o.source,h.valid.metadata.token⟩ shares ret) := by
  let asset : Address := ⟨token o.source,h.valid.metadata.token⟩
  let t := fetching p shares ret
  let q := Query.ready t
  have bound : Bound o t (Request.read asset t.env.owner) (Query.child t asset) :=
    ⟨h.same,h.rw,Request.balance t asset⟩
  change Handles o p.observations [] _ (readReserve o.entry p asset shares ret)
  unfold readReserve
  dsimp only
  split
  · exact .fault
  split
  · exact .fault
  change Handles o p.observations [] (asked o asset.val balanceOf [t.env.owner.val] k)
    (Query.invoke o.entry t asset shares ret [])
  unfold Query.invoke
  dsimp only
  split
  · exact .fault
  split
  · rename_i depth
    exact .depth (q:=StaticRead.declined q asset [shares,ret]) (.refused bound (.inl depth)) rfl
  cases ran : run (Query.entry t asset) (Query.child t asset) with
  | none => exact .missing bound ran
  | some a =>
    let fin := Query.finish t asset shares ret [] a
    simp only [Option.bind_some]
    apply Handles.asked (q:=fin) (ex:=a.exit) (.launched bound ran) rfl
    · intro bad
      have no : PeerCall.result a.exit = none := by
        change StaticRead.value (Wire.decode .uint a.exit) = none at bad
        unfold PeerCall.result
        cases d : Wire.decode .uint a.exit <;> try rfl
        rw [d] at bad; contradiction
      exact ⟨32,by rw [no];rfl⟩
    · intro n yes
      have ok : PeerCall.result a.exit = some n := PeerCall.reply.mpr (valueReply.mp yes)
      rw [ok]
      apply Handles.back
      have safe := Query.preserved ran ok shares ret []
      have live : Live o (Query.back t asset shares ret [] a) o.source :=
        ⟨safe.image.trans h.img,h.same,h.direct,h.rw,safe.locked.mpr h.busy,
          h.rep.same safe.storage,h.valid⟩
      exact cont _ live rfl safe.balance rfl (safe.size (by change 0 ≤ 64; decide)) n safe.mload _

end FormalEVM.Market.Liquidity
