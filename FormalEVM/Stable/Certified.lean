import FormalEVM.Stable.SwapComplete
import FormalEVM.Stable.SeedComplete
import FormalEVM.Stable.ViewWorld
import FormalEVM.Stable.Creation

namespace FormalEVM.Stable
open World World.Execution DSL.Examples.Stable
set_option maxRecDepth 16000
set_option maxHeartbeats 300000

def ViewSpec (q : View.Query) (s : DSL.State) (j : State) (f : Frame) :=
  ∃ n, (method q.method).output = .uint ∧ n < 2^256 ∧
    (∀ out t, q.admits s f out t ↔ out = {result := .success n} ∧ t = s) ∧
    run j f = some (q.receipt j f n) ∧ (q.receipt j f n).pending.ledger = j.ledger

inductive Response (k : Scopes) (z : System) (j : State) (f : Frame) : Method → Prop
  | read (q : View.Query) (spec : ViewSpec q z.pool j f) : Response k z j f q.method
  | seed (spec : Seed.WriteSpec k z j f) : Response k z j f .seed
  | trade (d : Route) (spec : Trade.WriteSpec d k z j f) : Response k z j f (swap d)

/-- `runtime` is the byte string fetched by the interpreter. Entry rejection
    also covers the window in which pool and token balances may differ. -/
structure Implements (runtime : EVM.Bytes) : Prop where
  rejects : ∀ (j : State) (f : Frame), AtPool f → j.ledger.code 257 = runtime →
    (¬ Free j f ∨ ∀ m, ¬ Decodes m (Pure.input f)) → Trade.Rejects j f
  unique : ∀ (i : EVM.Input) (m n : Method), Decodes m i → Decodes n i → m = n
  responds : ∀ (k : Scopes) (z : System) (j : State) (f : Frame) (m : Method),
    AtPool f → j.ledger.code 257 = runtime →
    (∀ a, listed a → Token.External.Profile (j.ledger.code (addr a))) →
    StorageRep (project j 257) z.pool →
    (∀ a, listed a → Token.Represents (k a) (project j (addr a)) (z.tokens a)) →
    Custody z.pool z.tokens → Tracked k f.sender.val →
    Free j f → Decodes m (Pure.input f) → Response k z j f m

theorem respond {k : Scopes} {z : System} {j : State} {f : Frame} {m : Method}
    (h : Linked k j z) (loc : AtPool f) (scope : Tracked k f.sender.val)
    (free : Free j f) (dec : Decodes m (Pure.input f)) : Response k z j f m := by
  have read : ∀ q : View.Query, Decodes q.method (Pure.input f) → Response k z j f q.method :=
    fun q yes => .read q (View.certified loc.native (h.image loc) free h.valid.valid (h.rep loc) yes)
  have trade : ∀ d : Route, Decodes (swap d) (Pure.input f) → Response k z j f (swap d) :=
    fun d yes => .trade d (Trade.certified h loc scope free yes)
  cases m with
  | reserves => exact read .reserves dec
  | adminFees => exact read .adminFees dec
  | totalShares => exact read .totalShares dec
  | seed => exact .seed (Seed.certified h loc scope free dec)
  | swapAB => exact trade .ab dec
  | swapAC => exact trade .ac dec
  | swapBA => exact trade .ba dec
  | swapBC => exact trade .bc dec
  | swapCA => exact trade .ca dec
  | swapCB => exact trade .cb dec

theorem certified : Implements code := by
  constructor
  · intro j f loc installed bad
    exact rejected loc.native (by rw [loc.target]; exact installed) bad
  · exact fun _ _ _ => unambiguous
  · intro k z j f m loc pool token rep funds valid
    exact respond ⟨pool,token,rep,funds,valid⟩ loc

end FormalEVM.Stable
