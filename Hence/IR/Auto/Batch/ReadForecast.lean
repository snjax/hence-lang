import Hence.IR.Auto.Batch.JournalEnvelope
import Hence.IR.Auto.Batch.JournalLeaf
import Hence.IR.Auto.Batch.MoveForecast

/-! Predict the fixed read schedule from logical peer states. An unsupported
query yields no forecast. A DSL denial can end before the scheduled reads. -/
namespace Hence.IR.Auto.Batch.Timed.Calls.ReadForecast
open FrameProof DSL.Fixed JournalReplay.Participants
set_option maxHeartbeats 1200000
variable {σ Scope : Type}

abbrev Path (σ : Type) := Disposition σ → Flow (Result σ) → List Header → Prop

/-- The answer provides one constructor of the existing gas certificate.
The continuation gets the word predicted by the peer specification. -/
inductive Answer (P : Path σ) (q : Request) where
  | word (n : Nat) (ok : ∀ {r hs k}, P r (k (.returned [n])) hs →
      P r (.call q k) (q.method::hs))
  | refused (ok : ∀ {hs k}, P (.denied []) (.call q k) (q.method::hs))

structure Reader (P : Path σ) where
  done : ∀ {r}, P (.done r) (.done r) []
  fail : ∀ {hs}, P (.denied []) .fail hs
  read : ∀ q : Request, q.method.view = true → Option (Answer P q)

structure Prediction (P : Path σ) (prog : Flow (Result σ)) (hs : List Header) where
  out : Disposition σ
  proof : P out prog hs

variable {P : Path σ}

def predict (reader : Reader P) : (hs : List Header) → (prog : Flow (Result σ)) →
    Option (Prediction P prog hs)
  | [], .done r => some ⟨.done r,reader.done⟩
  | _, .fail => some ⟨.denied [],reader.fail⟩
  | h::hs, .call q k => do
    guard (q.method.accepts q.args)
    if eq : q.method = h then
      if viewing : q.method.view = true then
        match ← reader.read q viewing with
        | .refused ok => return eq ▸ ⟨.denied [],ok⟩
        | .word n ok =>
          let tail ← predict reader hs (k (.returned [n]))
          return eq ▸ ⟨tail.out,ok tail.proof⟩
      else none
    else none
  | _, _ => none

private def require (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

def coins (hs : List Header) (ps : Peers) (keys : Keys) (book : Books)
    (listed : ∀ t, Decidable (ps t)) (tracked : ∀ t k, Decidable (keys t k)) :
    Reader (σ:=σ) (PredictedReads hs ps keys book) where
  done := .done
  fail := .fail
  read q _ := do
    let ⟨bound⟩ ← require (q.target < 2^160)
    let t : World.Address := ⟨q.target,bound⟩
    let _ := listed t
    let _ := tracked t
    let ⟨mem⟩ ← require (ps t)
    let ⟨called⟩ ← require (q.method ∈ hs)
    let ⟨seen⟩ ← require (∀ k ∈ readCells q, keys t k)
    match value : readValue q (book t) with
    | some n => return .word n fun tail => .query rfl mem called seen value tail
    | none => none

def leaf {peer : ReadPeer Scope} (oracle : MoveForecast.Oracle peer)
    (token owner : World.Address) (ledger : DSL.State) (valid : oracle.valid ledger) :
    Reader (σ:=σ) (LeafReads peer token owner ledger) where
  done := .done
  fail := .fail
  read q viewing := do
    let ⟨addr⟩ ← require (q.target = token.val)
    let ⟨called⟩ ← require (q.method ∈ peer.headers)
    let ⟨ans,_,agree⟩ ← oracle.step owner ledger q valid
    match val : ans.1.result with
    | .success n =>
      return .word n fun tail => .query addr called (by
        intro x ok
        rw [agree x (by simpa only [viewing] using ok),val]) tail
    | .failure _ =>
      let ⟨cap⟩ ← require (2048 ≤ peer.profile.cap)
      return .refused (.blocked addr called cap (by
        intro x ok n
        rw [agree x ok,val]
        nofun))

def request (reader : Reader P) (k : World.Execution.State) (s : σ)
    (d : Endpoint σ) (b : ReadEstimate) (i : ServiceReplay.Request) :=
  (predict reader b.methods (Remote.program d s (i.credit k) i.frame)).map Prediction.out

theorem certified {encode : σ → List Nat} {owner : World.Address} {k : World.Execution.State} {s : σ}
    {d : Endpoint σ} {b : ReadEstimate} {Q : ServiceReplay.Request → Path σ}
    (reader : ∀ i, Reader (Q i))
    (ok : NextFrame encode owner k d b fun i r => Q i r
      (Remote.program d s (i.credit k) i.frame) b.methods) :
    NextFrame encode owner k d b fun i r => request (reader i) k s d b i = some r := by
  intro i r direct opened paid mutable hit full gas h
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ok i p.out direct opened paid mutable hit full gas p.proof

end Hence.IR.Auto.Batch.Timed.Calls.ReadForecast
