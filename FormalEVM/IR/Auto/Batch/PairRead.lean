import FormalEVM.IR.Auto.Batch.PairQuery
import FormalEVM.IR.Auto.Batch.AccountTransfers

namespace FormalEVM.IR.Auto.Batch.Accounts
open EVM DSL.Fixed FrameProof
set_option maxHeartbeats 1000000

variable {σ : Type} {cols : Columns σ} {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels : List Nat} {ds : List (Endpoint σ)} {d : Endpoint σ}

def pairView (d : Endpoint σ) := d.header.view && d.header.inputs.length == 2

def pairEndpoint (cols : Columns σ) (name : String) : Endpoint σ :=
  PairQuery.endpoint cols.limits name

def pairResult (cols : Columns σ) : Surface.Report σ :=
  PairQuery.report cols.limits

def Reader (cols : Columns σ) (c : Bytes) (p : Bucket.Plan) (d : Endpoint σ) :=
  Surface.View c p d (Ready cols) ∨
  (pairEndpoint cols d.header.name = d ∧ Surface.ViewFor (pairResult cols) c p d (Ready cols))

namespace PairRead

def matchesSource (cols : Columns σ) (d : Endpoint σ) (ops : Emit) :=
  PairQuery.matchesSource cols.limits d ops

theorem link {ops : Emit} {tag : Nat}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (header : d.header ∈ ds.map Endpoint.header) (scan : jumpdests c = labels)
    (wire : FixedEntry.tag d.header = tag)
    (checked : check c p labels tag d.header ops = true)
    (body : matchesSource cols d ops) : Reader cols c p d := by
  have view := PairQuery.link (pairs := cols.limits) ok header scan wire checked body
  exact Or.inr ⟨view.1,fun j f a img native hit _ => view.2 j f a img native hit True.intro⟩

end PairRead
end FormalEVM.IR.Auto.Batch.Accounts
