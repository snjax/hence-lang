import FormalEVM.Flash.Repay
import FormalEVM.V1.Funding

namespace FormalEVM.Flash
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 630000

variable {j : State} {f : Frame} {k : Token.Scope} {s t : DSL.State}
  {p : Process} {c : V1.Site}

/-- Token call through any program site with the V1 packet shape. The bound
    includes cold access and EIP-150 retention, but no response decoding. -/
theorem tokenLive (op : opcode (c.atCall p) = 0xf1)
    (cert : c.Enabled k s p) (pool : p.env.owner.val = 256)
    (mutable : p.env.readOnly = false) (room : p.journal.depth+1 ≤ 1024)
    (child : V1.Child s (Token.method c.packet.method).name c.packet.args t)
    (funded : 38000 ≤ p.env.gas) :
    ∃ a, c.Result k s p a ∧ a.exit.success = true ∧
      Path (c.atCall p) (resume (c.ticket p) a) ∧
      p.env.gas ≤ (resume (c.ticket p) a).env.gas + 37100 := by
  obtain ⟨cost,need,post,proof⟩ := cert.budget pool mutable child
  have fee : c.fee p ≤ 2600 := by unfold V1.Site.fee; split <;> decide
  have bound : need ≤ 34500 := proof.limit
  have affordable : need ≤ c.offer p := by
    rw [c.forwarded_exact p]
    unfold V1.Site.budget
    omega
  obtain ⟨a,info,path⟩ := V1.Site.executed op (by omega) room cert
  have physical := info.summary.physical
  rw [c.entry,localRun] at physical
  change observe _ c.target
    (EVM.Storage.run (p.journal.ledger.code c.target) c.packet.input (context p.journal (c.child p))
      (c.offer p) (project p.journal c.target)) = some a at physical
  rw [proof.run _ affordable] at physical
  have actual := Option.some.inj physical
  have left : a.gasLeft = c.offer p - cost := by rw [←actual]
  refine ⟨a,info,by rw [←actual]; rfl,path,?_⟩
  have le := proof.le
  rw [info.resumeGas,left]
  unfold V1.Site.budget
  omega

namespace Repay

def reserve := 39000

theorem live (native : precompile f.codeAt = false) (installed : j.ledger.code f.codeAt = code)
    (pool : f.owner.val = 256) (ok : Allowed (phaseWord j f) f .repay)
    (cert : (route f).Enabled k s (prepare j f)) (room : j.depth+1 ≤ 1024)
    (child : V1.Child s "transferFrom" [f.sender.val,256,arg (Pure.input f) 4] t)
    (funded : reserve ≤ f.gas) :
    ∃ r a events, run j f = some r ∧ Receipt k s j f r a t events ∧
      f.gas ≤ r.gasLeft + reserve := by
  unfold reserve at funded ⊢
  let p := prepare j f
  have mutable : f.readOnly = false := ok.2.2.resolve_left (by decide)
  have head := (packet installed ok).path (by change 351 ≤ f.gas; omega)
  have op : opcode ((route f).atCall p) = 0xf1 := by
    rw [opcode,show image ((route f).atCall p) = code from installed]; rfl
  have gas : p.env.gas = f.gas - 351 := by
    change f.gas - 102 - 82 - 100 - 65 - 2 = _
    omega
  obtain ⟨a,info,yes,call,left⟩ := tokenLive (p := p) (c := route f) (t := t)
    op cert pool mutable room child (by omega)
  have resp := response (show image p = code from installed) info
  simp only [yes,↓reduceIte] at resp
  let q := (route f).after p a
  have remaining : q.env.gas = (resume ((route f).ticket p) a).env.gas - 41 := rfl
  have imageQ : image q = code := info.image_kept.trans installed
  have path := (head.trans call).trans (resp.path (by omega))
  have tail := (restore imageQ (show q.env.readOnly = false from mutable) rfl).path (by omega)
  have endStep := returned (tail := (route f).packet.tail) imageQ rfl
  have result := run_of_path native (path.trans tail) (halt endStep j)
  obtain ⟨u,events,ok'⟩ := receipt ok pool info yes
  have same : u = t := by
    have unique := (info.success yes).transition
    obtain ⟨logs,v,iff,_,_,_⟩ := unique
    obtain ⟨logs',actual⟩ := child
    have sender : (context ((route f).ticket p).entry ((route f).child p)).caller = 256 := pool
    have mode : (context ((route f).ticket p).entry ((route f).child p)).static = false := mutable
    have sole (state : DSL.State) (ev : List DSL.Effect) (adm : (route f).Admitted s state ev) :
        state = v := by
      apply ((iff ⟨.success 1,ev⟩ state).mp _).2
      rw [Token.Admits,info.arguments,sender,mode]
      exact adm
    exact (sole _ _ ok'.child).trans (sole t logs' actual).symm
  subst u
  refine ⟨_,a,events,result,ok',?_⟩
  change f.gas ≤ q.env.gas - 4 - 100 - 5 + 39000
  omega

end Repay
end FormalEVM.Flash
