import FormalEVM.Market.Liquidity.ExactPrice
import FormalEVM.Market.Liquidity.Factory
import FormalEVM.Market.Exact.Registry

/-! A new share issue requires a successful registry read, the market's
    own address as response, and the checked transfer from the provider. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
open DSL.Exchange (token factory)
open DSL.LP (supply)
set_option maxHeartbeats 600000
set_option maxRecDepth 48000

def freshCall (j : State) (p : Process) (target asset : Address) :=
  Exact.low j p (lookupFee p) <| Exact.registry j (lookup p) target asset 1568 [] fun u n =>
    issueResult j u asset u.cpu.memory n

theorem freshCallExact {o : Origin} {p : Process} {asset target : Address}
    (h : Live o p o.source) (cpu : p.cpu = ⟨1559,[],[]⟩) (word : cash p < EVM.modulus)
    (empty : supply o.source = 0) (coin : token o.source = asset.val)
    (fac : factory o.source = target.val) :
    eval o.entry p = freshCall o.entry p target asset := by
  let t := lookup p
  let q := Find.ready t asset 1568 []
  have valid : 1568 ∈ EVM.jumpdests code := by rw [destinations]; decide
  have stack : t.cpu.stack = [asset.val,1568] := by
    change [(localState p).current 0,1568] = [asset.val,1568]
    rw [h.rep.token,coin]
  have slot : (project t.journal t.env.owner).current Find.slot = target.val := by
    change (project (patch p.journal p.env.owner ((localState p).touch 0))
      p.env.owner).current Find.slot = target.val
    rw [project_patch]; exact h.rep.factory.trans fac
  unfold freshCall
  apply Exact.adv (lookupPath h.img cpu)
  apply Exact.find (asset:=asset) (target:=target) (show image t = code from h.img)
    rfl stack slot (by decide) valid
  intro a n ran _
  let fin := StaticRead.finish q target (Exchange.Factory.query asset) [1568] a
  have eq : fin.journal.ledger = q.journal.ledger := StaticRead.ledger ran [1568]
  have live : Live o (Gate.back fin 1568 [n] 65) o.source := by
    refine ⟨?_,h.same,h.direct,h.rw,?_,h.rep.same ?_,h.valid⟩
    · change fin.journal.ledger.code p.env.codeAt = code
      rw [eq];exact h.img
    · change Gate.locked fin.journal p.env.owner
      rw [Gate.locked,eq]; exact h.busy
    · change fin.journal.ledger.state.current p.env.owner = _
      rw [eq]; exact lookupPersistent p asset
  refine issueExact (found:=n) live rfl ?_ ?_ empty coin
  · have len : q.cpu.memory.length = 36 := by
      change (Find.payload asset []).length = 36
      simp [Find.payload,Exchange.Factory.query]
    change (StaticRead.memory q a.exit).length = 64
    rw [StaticRead.memory_length (by omega),len]; decide
  · change fin.journal.ledger.balance p.env.owner < EVM.modulus
    rw [eq]; exact word

end FormalEVM.Market.Liquidity
