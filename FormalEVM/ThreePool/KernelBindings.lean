import FormalEVM.IR.Auto.KernelReplay
import FormalEVM.ThreePool.Bindings

/-! The uses of the same time-dependent calculation. A linker must
prove the internal call against its own code and return addresses. -/
namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool

def ampWords (a : Pool) := a.initialA < modulus ∧ a.futureA < modulus ∧
    a.initialTime < modulus ∧ a.futureTime < modulus

def quoteA := [0]
def changeA := [11]
def freezeA := [12]

theorem ampNames : (pick methods (quoteA ++ changeA ++ freezeA)).map (·.header.name) =
    ["A","ramp_A","stop_ramp_A"] := by decide +kernel

def ampQuery (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods quoteA).length = quoteA.length ∧
    ∀ d ∈ pick methods quoteA, Query.Linked c p (Eventful.Ready ampWords storage) [13,12,11,10] d

def ampAction (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods freezeA).length = freezeA.length ∧
    ∀ d ∈ pick methods freezeA, Eventful.Linked Events.all ampWords c p storage d

def ampChange (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods changeA).length = changeA.length ∧
    ∀ d ∈ pick methods changeA, Eventful.Linked Events.all ampWords c p storage d

variable {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row} {labels : List Nat}

theorem ampQueryOf (ts : List Query.Trace)
    (entries : FixedEntry.Checked c p abi.methods rows)
    (destinations : jumpdests c = labels)
    (paths : verifyWith Query.check c p labels (pick methods quoteA) (pick tags quoteA) ts = true)
    (lifted : obligations (Query.Implements (Eventful.Ready ampWords storage) [13,12,11,10])
      (pick methods quoteA) ts) : ampQuery c p :=
  certifyWith Query.check (P := Query.Implements (Eventful.Ready ampWords storage) [13,12,11,10])
    entries destinations allTags (by decide +kernel) paths lifted
    (fun h m s id ok imp => Query.link h m s id ok imp)

theorem ampActionOf (ts : List FrameProof.Flow)
    (entries : FixedEntry.Checked c p abi.methods rows)
    (destinations : jumpdests c = labels)
    (paths : FrameProof.verify c p labels (pick methods freezeA) (pick tags freezeA) ts = true)
    (lifted : obligations (Eventful.Implements Events.all ampWords storage)
      (pick methods freezeA) ts) : ampAction c p :=
  FrameProof.certify (P := Eventful.Implements Events.all ampWords storage) entries destinations
    allTags (by decide +kernel) paths lifted (fun h m s id ok imp => Eventful.link h m s id ok imp)

theorem ampChangeOf (ts : List FrameProof.Flow)
    (entries : FixedEntry.Checked c p abi.methods rows)
    (destinations : jumpdests c = labels)
    (paths : FrameProof.verify c p labels (pick methods changeA) (pick tags changeA) ts = true)
    (lifted : obligations (Eventful.Implements Events.all ampWords storage)
      (pick methods changeA) ts) : ampChange c p :=
  FrameProof.certify (P := Eventful.Implements Events.all ampWords storage) entries destinations
    allTags (by decide +kernel) paths lifted (fun h m s id ok imp => Eventful.link h m s id ok imp)

end FormalEVM.ThreePool
