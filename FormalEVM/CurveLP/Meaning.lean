import FormalEVM.CurveLP.Layout
import FormalEVM.CurveLP.Code
import FormalEVM.LP.Meaning
import FormalEVM.DSL.CurveLP.Ledger
import FormalEVM.DSL.CurveLP.Views

namespace FormalEVM.CurveLP
open EVM IR DSL.CurveLP
open Token (arg)

def result (unit : Bool) (x : Nat) := if unit then [] else write 32 x

/-- Exact storage-machine realization for a method with no child calls.
    Successful writes retain the complete journal, including refund and warmth.
    The gas threshold includes the stipend rule and is independent of gas sent. -/
inductive Realizes (live : LP.Scope) (e : Storage.Env) (i : Input) (unit : Bool)
    (st : Storage.State) (s : DSL.State) : DSL.Outcome × DSL.State → Prop
  | success {t : DSL.State} {x : Nat} {trace : List DSL.Effect} {final : Storage.State}
      (fits : x < modulus) (valid : Valid t) (rep : Represents live final t)
      (logs : LP.Emitted e st trace final.logs)
      (done : Finished code i e st LP.reserve false (result unit x) final) :
      Realizes live e i unit st s (⟨.success x,trace⟩,t)
  | failure (done : Finished code i e st LP.reserve true [] st) :
      Realizes live e i unit st s (DSL.LP.failed .empty s)
  | staticViolation (ro : e.static = true)
      (done : ∀ gas, Storage.run code i e gas st = (.exception,st)) :
      Realizes live e i unit st s (DSL.LP.failed .staticViolation s)

variable {live : LP.Scope} {e : Storage.Env} {i : Input} {st : Storage.State} {s : DSL.State}

theorem Realizes.read {m : Token.Method} {v : Nat}
    (checked : LP.Realization code live e i m st s (⟨.success v,[]⟩,s))
    (h : Valid s) (rep : Represents live st s)
    (same : (LP.commit st e i m).current = st.current) :
    Realizes live e i false st s (⟨.success v,[]⟩,s) := by
  cases checked with
  | success fits _ _ logs done =>
    exact .success fits h (rep.same same) logs done

end FormalEVM.CurveLP
