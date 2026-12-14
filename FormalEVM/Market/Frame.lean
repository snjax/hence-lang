import FormalEVM.Market.Local

namespace FormalEVM.Market
open World World.Execution
open World.Calls (precompile)
open Exchange
set_option maxHeartbeats 900000
set_option maxRecDepth 32000

variable {j : State} {f : Frame} {live : LP.Scope} {m : Method} {s : DSL.State}

def LocalFrame (live : LP.Scope) (j : State) (f : Frame) (m : Method) (s : DSL.State) :=
  ∃ out t, (∀ o u, admits s (context j f) (Pure.input f) m o u ↔ (o,u) = (out,t)) ∧
    LocalEffectAt 115 live j f m s (out,t)

/-- The 115 gas lock check is included on all branches, including an
    exception at a static write and an SSTORE stipend shortfall. -/
theorem localFrame (native : precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (internal : localCall m) (ok : Decodes m (Pure.input f)) (v : DSL.Exchange.Valid s)
    (rep : Represents live (project j f.owner) s) (sep : LP.Separate live)
    (used : Uses live (context j f) (Pure.input f) m) : LocalFrame live j f m s := by
  obtain ⟨out,t,spec,execution⟩ := localVerified (e := context j f) internal ok f.sender.isLt v rep sep used
  refine ⟨out,t,spec,?_⟩
  generalize (out,t) = r at *
  cases execution with
  | success fits valid clean next logs done =>
    exact .success fits valid clean next logs (installed.receipt img native free done)
  | failure done => exact .failure (installed.receipt img native free done)
  | staticViolation ro done => exact .staticViolation ro (installed.exception img native free done)

theorem rejected (native : precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (hit : IR.Region.sig (Pure.input f) = (arm m).tag) (bad : ¬ Decodes m (Pure.input f)) :
    LocalReceipt j f 415 true [] (project j f.owner) :=
  installed.receipt img native free (malformed hit bad _ _)

end FormalEVM.Market

