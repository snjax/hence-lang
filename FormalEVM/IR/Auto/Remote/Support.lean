import FormalEVM.IR.Auto.Remote.Memory
import FormalEVM.World.ExecutionStorage

/-!
Completeness of the world exposed to an external call. A supported peer
can fail, exhaust its gas, or return arbitrary bytes. The only excluded
result is absence of a model for its actual execution.
-/
namespace FormalEVM.DSL.Fixed

variable {α β : Type} {P Q : Request → Prop} {m : Flow α}

/-- A request policy must cover every continuation, including a continuation
selected by an unexpected or malformed reply. -/
def Flow.Requests (P : Request → Prop) : Flow α → Prop
  | .call req resume => P req ∧ ∀ reply, Flow.Requests P (resume reply)
  | .done _ | .fail | .reason _ => True

theorem Flow.Requests.bind {k : α → Flow β} (h : m.Requests P)
    (rest : ∀ x, (k x).Requests P) : (m >>= k).Requests P := by
  induction m with
  | done x => exact rest x
  | call _ _ ih => exact ⟨h.1, fun reply => ih reply (h.2 reply)⟩
  | _ => trivial

theorem Flow.Requests.weaken (h : m.Requests P)
    (each : ∀ r, P r → Q r) : m.Requests Q := by
  induction m with
  | call req _ ih => exact ⟨each req h.1, fun reply => ih reply (h.2 reply)⟩
  | _ => trivial

end FormalEVM.DSL.Fixed

namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed

abbrev Images := Address → EVM.Bytes

/-- Project a reached call onto the facts needed to use a peer certificate.
The frame carries the exact selector, arguments, caller and zero value.
The storage, balances and gas may differ between successive calls. -/
structure Child (images : Images) (caller : Address) (req : Request)
    (j : State) (f : World.Frame) : Prop where
  imagesEq : j.ledger.code = images
  positive : 0 < j.depth
  depth : j.depth ≤ 1024
  warm : j.warm f.codeAt = true
  target : req.target = f.codeAt.val
  direct : f.codeAt = f.owner
  sender : f.sender = caller
  zero : f.value = 0
  abi : f.data = calldata req
  static : req.method.view = true → f.readOnly = true

def Supported (images : Images) (caller : Address) (req : Request) : Prop :=
  ∀ ⦃j f⦄, Child images caller req j f → ∃ o, run j f = some o

/-- Stronger option for reusable peers with all-input certificates. -/
def Peer (images : Images) (addr : Address) : Prop :=
  ∀ ⦃j : State⦄ ⦃f : World.Frame⦄, j.ledger.code = images → f.codeAt = addr →
    f.owner = addr → f.value = 0 → ∃ o, run j f = some o

variable {images : Images} {addr caller : Address} {req : Request} {code : EVM.Bytes}

theorem Peer.supported (h : Peer images addr) (address : req.target = addr.val) :
    Supported images caller req := by
  intro j f c
  have called : f.codeAt = addr := Fin.ext (c.target.symm.trans address)
  exact h c.imagesEq called (c.direct.symm.trans called) c.zero

theorem Peer.pure {quote : EVM.Input → EVM.Bill} (native : Calls.precompile addr = false)
    (installed : images addr = code)
    (body : ∀ i gas, EVM.run code i gas = (quote i).settle gas) : Peer images addr := by
  intro j f img called _ _
  exact ⟨_,run_pure (by rw [called,native]) (by rw [img,called,installed]) body⟩

theorem Peer.storage (native : Calls.precompile addr = false) (installed : images addr = code)
    (body : ∀ i e gas s, (EVM.Storage.run code i e gas s).1 ≠ .unsupported) :
    Peer images addr := by
  intro j f img called _ _
  have good : (localRun j f).1 ≠ .unsupported := by
    unfold localRun; rw [img,called,installed]; apply body
  rw [run_storage (by rw [called,native]) good, observe]
  cases h : (localRun j f).1
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · exact False.elim (good h)

/-- A finite list of installed peers suffices when all DSL targets lie in it. -/
def Registry (images : Images) (peers : List Address) : Prop :=
  ∀ a ∈ peers, Peer images a

variable {peers : List Address}

theorem Registry.nil : Registry images [] := by simp [Registry]

theorem Registry.cons (head : Peer images addr) (tail : Registry images peers) :
    Registry images (addr :: peers) := by
  intro a mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact head
  · exact tail a h

theorem Registry.supported {α : Type} {m : DSL.Fixed.Flow α}
    (h : Registry images peers) (targets : m.Requests fun r => r.target ∈ peers.map Fin.val) :
    m.Requests (Supported images caller) := by
  refine targets.weaken ?_
  intro r hr
  obtain ⟨a,mem,eq⟩ := List.mem_map.mp hr
  exact (h a mem).supported eq.symm

end FormalEVM.IR.Auto.FrameProof.Remote
