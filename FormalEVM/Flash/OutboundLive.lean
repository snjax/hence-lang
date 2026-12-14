import FormalEVM.Flash.Funding
import FormalEVM.World.Metered
import FormalEVM.V1.Funding

namespace FormalEVM.Flash
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 620000

variable {p : Process} {c : Outbound} {k : Token.Scope} {s t : DSL.State} {r : Outcome}

namespace Outbound

theorem feeBound (c : Outbound) (p : Process) : c.fee p ≤ 2600 := by
  unfold fee
  split <;> decide

theorem budgeted (c : Outbound) (p : Process) (n : Nat)
    (enough : n + n / 63 + 2600 ≤ p.env.gas) :
    n ≤ (c.child p).gas := by
  have fee := c.feeBound p
  change n ≤ c.offer p
  unfold offer budget forwarded
  omega

theorem live (installed : image p = code) (room : p.journal.depth + 1 ≤ 1024)
    (ran : run (c.ticket p).entry (c.child p) = some r)
    (kept : r.pending.ledger.code p.env.codeAt = code)
    (ok : c.Accepted r.exit) (bound : Nat) (used : (c.child p).gas ≤ r.gasLeft + bound)
    (funded : bound + 2641 ≤ p.env.gas) :
    Path (c.atCall p) (c.after p r) ∧ p.env.gas ≤ (c.after p r).env.gas + (bound + 2641) := by
  have fee := c.feeBound p
  have charge : c.site.charge ≤ 41 := by unfold Site.charge Site.tailCost; split <;> decide
  have entered : beginCall (c.atCall p) = .entered (c.ticket p) := by
    rw [c.begin p installed,ite_eq_right (by omega),ite_eq_right (by omega)]
  have path := Path.enter entered ran (metered ran)
  let q := resume (c.ticket p) r
  have imageAfter : image q = code := by
    change (r.finish (p.journal.touch c.target)).ledger.code p.env.codeAt = code
    rw [Attempt.finish,ite_eq_left ok.1]
    exact kept
  have st := Site.inspect c.site imageAfter
    (show q.cpu = ⟨c.site.pc+1,[if r.exit.success then 1 else 0],c.copy (data r.exit)⟩
      from rfl) (c.space _)
  rw [show q.returnData = data r.exit from rfl,
    ite_eq_left ((c.charge_iff _).mpr ok),c.copied ok.2.1] at st
  have left : p.env.gas ≤ q.env.gas + (2600 + bound) := by
    change c.offer p ≤ _ at used
    change p.env.gas ≤ p.env.gas - c.fee p - c.offer p + r.gasLeft + (2600 + bound)
    omega
  refine ⟨path.trans (st.path (by omega)),?_⟩
  change p.env.gas ≤ q.env.gas - c.site.charge + (bound + 2641)
  omega

end Outbound

namespace Loan
open DSL.Examples.Token (bal)

theorem tokenRun (c : Outbound) (asset : Asset k s p.journal)
    (target : c.target = 30)
    (covers : ∀ m, Token.Decodes m (Pure.input (c.child p)) →
      Token.Covers k (Pure.input (c.child p)) (context p.journal (c.child p)) m) :
    ∃ r, run (c.ticket p).entry (c.child p) = some r ∧
      Token.External.Summary k s (c.ticket p).entry (c.child p) r := by
  apply Token.External.Ready.exec
  rw [c.entry]
  have own : (c.child p).owner = 30 := target
  have tag : (c.child p).codeAt = 30 := target
  refine ⟨by rw [tag]; decide,?_,asset.valid,?_,covers⟩
  · rw [tag]; exact asset.installed
  · rw [own]; exact asset.rep

theorem queryLive (installed : image p = code) (asset : Asset k s p.journal)
    (target : c.target = 30) (args : Pure.input (c.child p) = account)
    (read : c.site.boolean = false) (room : p.journal.depth + 1 ≤ 1024)
    (funded : 5000 ≤ p.env.gas) :
    ∃ r, Read c k s p r ∧ p.env.gas ≤ (c.after p r).env.gas + 4914 := by
  have decode : Token.Decodes .balanceOf (Pure.input (c.child p)) := args.symm ▸ balanceQuery
  have key : Token.arg (Pure.input (c.child p)) 4 = 256 := by rw [args]; rfl
  obtain ⟨a,ran,result⟩ := tokenRun c asset target (by
    intro m ok
    rw [Token.unambiguous ok decode,Token.Covers,key]
    exact asset.tracked)
  let frame := c.child p
  have owner : frame.owner = 30 := target
  have codeAt : frame.codeAt = 30 := target
  have dataEq := result.physical
  rw [c.entry,localRun] at dataEq
  change observe _ frame.owner (EVM.Storage.run (p.journal.ledger.code frame.codeAt)
    (Pure.input frame) (context p.journal frame) frame.gas (project p.journal frame.owner)) = _ at dataEq
  have rep := asset.rep _ asset.tracked
  have proof := Token.balanceOfCertified decode (context p.journal frame)
    (project p.journal 30) s asset.valid frame.sender.isLt (by rw [key]; exact rep)
  have gas : 2273 ≤ frame.gas := c.budgeted p 2273 (by omega)
  have rate := EVM.Storage.readBound ((project p.journal 30).warm (Token.balanceSlot 256))
  rw [owner,codeAt,asset.installed,proof.2,key,Token.readResult,ite_eq_right (by omega)] at dataEq
  have exactAnswer := Option.some.inj dataEq
  have yes : c.Accepted a.exit := by
    rw [←exactAnswer]
    exact ⟨rfl,by change 32 ≤ (EVM.write 32 _).length; simp,fun b => (Bool.false_ne_true (read.symm.trans b)).elim⟩
  have kept : a.pending.ledger.code p.env.codeAt = code := by
    rw [result.isolated,c.entry]; exact installed
  obtain ⟨path,left⟩ := Outbound.live installed room ran kept yes 2273 (by
    rw [←exactAnswer]
    change frame.gas ≤ frame.gas - (173 + EVM.Storage.sloadCost
      ((project p.journal 30).warm (Token.balanceSlot 256))) + 2273
    omega) (by omega)
  have checked : Checked c k s p a := ⟨result,yes,path⟩
  exact ⟨a,checked.read asset target args,left⟩

end Loan
end FormalEVM.Flash
