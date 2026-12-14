import FormalEVM.Exchange.Local
import FormalEVM.World.LocalReceipt

namespace FormalEVM.Exchange
open World World.Execution
open World.Calls (precompile)
open Token (arg)
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

/-- A frame's storage and sender follow the EVM context, which can differ
    from the code address for delegated execution. -/
def changes (j : State) (f : Frame) (m : Method) :=
  commit (project j f.owner) (context j f) (Pure.input f) m

inductive LocalEffectAt (cap : Nat) (live : LP.Scope) (j : State) (f : Frame) (m : Method)
    (s : DSL.State) : DSL.Outcome × DSL.State → Prop
  | success {t : DSL.State} {x : Nat} {trace : List DSL.Effect}
      (fits : x < EVM.modulus) (valid : DSL.Exchange.Valid t)
      (clean : DSL.Ambient.Clean s → DSL.Ambient.Clean t)
      (rep : Represents live (changes j f m) t)
      (logs : LP.Emitted (context j f) (project j f.owner) trace (changes j f m).logs)
      (done : LocalReceipt j f (cap+LP.reserve) false (output m x) (changes j f m)) :
      LocalEffectAt cap live j f m s (⟨.success x,trace⟩,t)
  | failure (done : LocalReceipt j f (cap+LP.reserve) true [] (project j f.owner)) :
      LocalEffectAt cap live j f m s (DSL.LP.failed .empty s)
  | staticViolation (ro : f.readOnly = true) (done : run j f = some ⟨j,.exception,0,[]⟩) :
      LocalEffectAt cap live j f m s (DSL.LP.failed .staticViolation s)

abbrev LocalEffect := LocalEffectAt 0

variable {j : State} {f : Frame} {live : LP.Scope} {m : Method} {s : DSL.State}

def LocalFrame (live : LP.Scope) (j : State) (f : Frame) (m : Method) (s : DSL.State) :=
  ∃ out t, (∀ o u, admits s (context j f) (Pure.input f) m o u ↔ (o,u) = (out,t)) ∧
    LocalEffect live j f m s (out,t)

theorem localFrame (native : precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code)
    (internal : localCall m) (ok : Decodes m (Pure.input f)) (v : DSL.Exchange.Valid s)
    (rep : Represents live (project j f.owner) s) (sep : LP.Separate live)
    (used : Uses live (context j f) (Pure.input f) m) : LocalFrame live j f m s := by
  obtain ⟨out,t,spec,execution⟩ := localVerified (e := context j f) internal ok f.sender.isLt v rep sep used
  refine ⟨out,t,spec,?_⟩
  generalize (out,t) = r at *
  cases execution with
  | success fits valid clean next logs done =>
    exact .success fits valid clean next logs (localReceipt native img done)
  | failure done => exact .failure (localReceipt native img done)
  | staticViolation ro done => exact .staticViolation ro (localException native img (done _))

theorem refused (native : precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code)
    (bad : ∀ m, ¬ Decodes m (Pure.input f)) :
    LocalReceipt j f 300 true [] (project j f.owner) :=
  localReceipt native img (malformed _ bad _ _)

end FormalEVM.Exchange
