import FormalEVM.Market.Liquidity.Closing
import FormalEVM.World.GateSites

/-! Preserve the pool representation across the calls that can mutate world
    state. A successful token transfer need not be trusted for this result. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
set_option maxHeartbeats 900000
set_option maxRecDepth 48000

structure Live (o : Origin) (p : Process) (s : DSL.State) : Prop where
  img : image p = code
  same : p.env.owner = o.pool
  direct : p.env.codeAt = p.env.owner
  rw : p.env.readOnly = false
  busy : Gate.locked p.journal p.env.owner
  rep : Exchange.Represents o.scope (localState p) s
  valid : DSL.Exchange.Valid s

variable {o : Origin} {p : Process} {s t : DSL.State} {fee eth tokens shares ret : Nat}
  {b : EVM.Frame} {asset : Address} {r : Transfer.Request} {tail : List Nat}
  {a : Outcome} {mem : Bytes}

theorem Live.gate (h : Live o p s) : Gate.Installed (p.journal.ledger.code p.env.owner) reject := by
  rw [← h.direct,show p.journal.ledger.code p.env.codeAt = code from h.img]
  exact installed

theorem Live.step (h : Live o p s) (fee : Nat) (b : EVM.Frame) :
    Live o (next p fee b p.journal) s :=
  ⟨h.img,h.same,h.direct,h.rw,h.busy,h.rep,h.valid⟩

theorem Live.commit {bill : Bill} {st : EVM.Storage.State} (h : Live o p s)
    (writes : Commit p o.scope t bill b st) (ok : DSL.Exchange.Valid t) :
    Live o (applyStorage p bill.used b st) t :=
  ⟨writes.img,h.same,h.direct,h.rw,h.busy,writes.rep,ok⟩

theorem Live.returned (h : Live o p s) (site : Prepared p asset r ret tail)
    (ran : Answered p asset r ret tail a) :
    Live o (Token.resumed p asset r ret tail a) s := by
  let q := Token.ready p asset r ret tail
  have safe := (Gate.transfer (p:=q) (request:=r) (token:=asset) h.gate h.busy ran (ret::tail)).2
  refine ⟨(site.returned ran).1,h.same,h.direct,h.rw,safe.held h.busy,h.rep.same ?_,h.valid⟩
  have eq : (localState q).current = (localState p).current := by
    change (project (patch p.journal p.env.owner ((localState p).touch 0)) p.env.owner).current = _
    rw [project_patch]; rfl
  exact safe.intact.persistent.trans eq

theorem Live.paid (h : Live o p s) (cpu : p.cpu = paying p mem eth tokens shares)
    (ran : run (Send.entry p p.env.sender eth) (Send.child p p.env.sender eth) = some a)
    (ok : a.exit.success = true) :
    Live o (afterSend p eth tokens shares a) s := by
  obtain ⟨img,_,storage,_⟩ := sent h.img cpu ran
  refine ⟨img,h.same,h.direct,h.rw,?_,h.rep.same storage,h.valid⟩
  let j := Send.entry p p.env.sender eth
  have codes : j.ledger.code = p.journal.ledger.code := by
    simp only [j,Send.entry,Calls.Ledger.transfer]; split <;> rfl
  have transient : j.ledger.state.transient = p.journal.ledger.state.transient := by
    simp only [j,Send.entry,Calls.Ledger.transfer]; split <;> rfl
  have gate : Gate.Installed (j.ledger.code p.env.owner) reject := codes.symm ▸ h.gate
  have busy : Gate.locked j p.env.owner := by
    rw [Gate.locked, transient]; exact h.busy
  have safe := Gate.covered (j:=j) gate busy (fun e => e) ran
  change Gate.locked (Send.finish p p.env.sender eth [eth,tokens,shares] a).journal p.env.owner
  rw [Send.commit ok]
  change a.pending.ledger.state.transient p.env.owner 0 ≠ 0
  rw [safe.root.after.transient]
  exact busy

end FormalEVM.Market.Liquidity
