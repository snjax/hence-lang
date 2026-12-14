import FormalEVM.Market.Liquidity.Reserve

/-! A new pool asks the factory to confirm the direct registration. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
open DSL.Exchange (token factory)
set_option maxHeartbeats 600000
set_option maxRecDepth 48000

variable {o : Origin} {p : Process}

def factoryCall (o : Origin) (k : Continue) : Model :=
  asked o (factory o.source) DSL.Exchange.Full.Liquidity.registry [token o.source] k

theorem lookupPersistent (p : Process) (asset : Address) :
    (localState (Find.ready (lookup p) asset 1568 [])).current = (localState p).current := by
  let t := lookup p
  change (project (patch t.journal t.env.owner ((localState t).touch Find.slot))
    t.env.owner).current = _
  rw [project_patch]
  change (project (patch p.journal p.env.owner ((localState p).touch 0))
    p.env.owner).current = _
  rw [project_patch]; rfl

theorem factoryReceipt (h : Live o p o.source) (cpu : p.cpu = ⟨1559,[],[]⟩)
    (k : Continue)
    (cont : ∀ q : Process, Live o q o.source → q.env = {p.env with gas := q.env.gas} →
      cash q = cash p → ∀ n, q.cpu = ⟨1568,[n],q.cpu.memory⟩ → q.cpu.memory.length = 64 →
      ∀ tr, Checks o q tr (k n tr)) :
    Checks o p [] (factoryCall o k) := by
  let asset : Address := ⟨token o.source,h.valid.metadata.token⟩
  let target : Address := ⟨factory o.source,h.valid.metadata.factory⟩
  let t := lookup p
  let q := Find.ready t asset 1568 []
  have bound : Bound o t (Exchange.Factory.request target asset)
      (StaticRead.child q target (Exchange.Factory.query asset)) :=
    ⟨h.same,h.rw,Request.find t target asset 1568 []⟩
  unfold Checks
  rw [registry (factory:=target) (asset:=asset) h.img cpu h.rep.token h.rep.factory]
  split
  · exact .fault
  split
  · exact .fault
  change Handles o p.observations [] (asked o target.val Exchange.Factory.signature [asset.val] k)
    (Find.invoke o.entry q target asset 1568 [])
  unfold Find.invoke
  split
  · exact .fault
  split
  · rename_i depth
    exact .depth (q:=StaticRead.declined q target [1568]) (.refused bound (.inl depth)) rfl
  cases ran : run (StaticRead.entry q target)
      (StaticRead.child q target (Exchange.Factory.query asset)) with
  | none => exact .missing bound ran
  | some a =>
    let fin := StaticRead.finish q target (Exchange.Factory.query asset) [1568] a
    simp only [Option.bind_some]
    apply Handles.asked (q:=fin) (ex:=a.exit) (.launched bound ran) rfl
    · intro bad
      change StaticRead.answer a.exit = none at bad
      exact ⟨_,by rw [Find.settle,bad]⟩
    intro n ok
    change StaticRead.answer a.exit = some n at ok
    rw [Find.settle,ok]
    apply Handles.back
    have eq : fin.journal.ledger = q.journal.ledger := StaticRead.ledger ran [1568]
    have live : Live o (Gate.back fin 1568 [n] 65) o.source := by
      refine ⟨?_,h.same,h.direct,h.rw,?_,h.rep.same ?_,h.valid⟩
      · change fin.journal.ledger.code p.env.codeAt = code
        rw [eq];exact h.img
      · change Gate.locked fin.journal p.env.owner
        rw [Gate.locked,eq]; exact h.busy
      · change fin.journal.ledger.state.current p.env.owner = _
        rw [eq]; exact lookupPersistent p asset
    refine cont _ live rfl ?_ n rfl ?_ _
    · change fin.journal.ledger.balance p.env.owner = _
      rw [eq]; rfl
    · have len : q.cpu.memory.length = 36 := by
        change (Find.payload asset []).length = 36
        simp [Find.payload,Exchange.Factory.query]
      change (StaticRead.memory q a.exit).length = 64
      rw [StaticRead.memory_length (by omega),len]; decide

end FormalEVM.Market.Liquidity
