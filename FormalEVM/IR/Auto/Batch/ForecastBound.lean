import FormalEVM.IR.Auto.Batch.Forecast

/-! Convert the existing gas certificates to a runnable table. The prediction
    interpreter never gets a trace, a user-supplied result or a gas oracle. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {σ α : Type} {c : Bytes} {p : Bucket.Plan} {pre : σ → Storage.State → Prop}
    {encode : σ → List Nat} {d : Endpoint σ} {hs : List Header} {n : Nat}

/-- The only assumptions left on the physical world are made at entry.
    The conclusion includes actual EVM success and exact ABI return bytes. -/
def Bound (c : Bytes) (pre : σ → Storage.State → Prop) (reads : Bool)
    (d : Endpoint σ) (hs : List Header) (frame : Nat) :=
  ∀ {j : State} {f : World.Frame} {a : σ} {ns : List Nat} {l : Ledger}
    (prediction : Plan reads ns f.owner l hs (Remote.program d a j f)),
    j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    Region.allowed d.header.size (World.Pure.input f) →
    Remote.Ready j f (if reads then !d.header.view else true) → pre a (project j f.owner) →
    Ready (listed ns) (keys prediction.cells) f.owner j l.val → j.depth + 1 ≤ 1024 →
    f.owner.val ≠ 0 → separated prediction.cells = true →
    Remote.Reserve.Runs (fun gas => World.Execution.run j {f with gas}) frame
      (fun o => o.exit = .returned (payload prediction.result.values))

theorem ofRead {tr : Remote.Hint} (effects : TokenPeer.Effects catalog Token.code)
    (funded : ReadFunded c p pre encode d tr.2) (price : readEstimate hs tr.2 = some n) :
    Bound c pre true d hs (frameEstimate p d.header n) := by
  intro j f a ns l pred img native hit allow ready rep peers depth _ sep gas enough
  obtain ⟨o,run,success,_,_,exit,_,rfl,_⟩ :=
    funded img native hit allow ready rep peers depth effects
      (pred.proof _ (includes sep)) price gas enough
  exact ⟨o,run,success,exit⟩

theorem ofMove {tr : Remote.Sequence.Trace}
    (funded : MoveFunded c p pre encode d tr) (price : moveEstimate hs tr = some n) :
    Bound c pre false d hs (frameEstimate p d.header n) := by
  intro j f a ns l pred img native hit allow ready rep peers depth nz sep gas enough
  obtain ⟨o,run,success,_,_,exit,_,rfl,_⟩ :=
    funded img native hit allow ready rep peers depth nz
      (pred.proof _ (includes sep)) price gas enough
  exact ⟨o,run,success,exit⟩

structure Row (c : Bytes) (pre : σ → Storage.State → Prop) where
  reads : Bool
  endpoint : Endpoint σ
  schedule : List Header
  frame : Nat
  proof : Bound c pre reads endpoint schedule frame

variable {reads : Bool} {meaning : Endpoint σ → α → Prop} {price : List Header → α → Option Nat}

/-- Failed estimates on other methods do not prevent forecasting a supported
    method. Every retained row inherits its own whole-frame theorem. -/
def rowsOf (cert : ∀ {d t hs n}, meaning d t → price hs t = some n →
    Bound c pre reads d hs (frameEstimate p d.header n)) :
    (ds : List (Endpoint σ)) → (groups : List (List Header)) →
    (bs : List (Option TokenEstimate)) → TokenRows meaning price p ds groups bs → List (Row c pre)
  | d::ds, hs::more, some b::bs, h =>
    ⟨reads, d, hs, b.frame, by
      obtain ⟨t,hf,eq⟩ := h.1
      obtain ⟨n,est,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact cert hf est⟩ :: rowsOf cert ds more bs h.2
  | _::ds, _::more, none::bs, h => rowsOf cert ds more bs h.2
  | _, _, _, _ => []

def readTable {ds : List (Endpoint σ)} {groups : List (List Header)}
    (effects : TokenPeer.Effects catalog Token.code)
    (rows : Option {bs : List (Option TokenEstimate) //
      TokenRows (fun d (t : Remote.Hint) => ReadFunded c p pre encode d t.2)
        (fun methods t => readEstimate methods t.2) p ds groups bs}) : Option (List (Row c pre)) :=
  rows.map fun r => rowsOf (reads := true) (fun h e => ofRead effects h e) ds groups r.val r.property

def moveTable {ds : List (Endpoint σ)} {groups : List (List Header)}
    (rows : Option {bs : List (Option TokenEstimate) //
      TokenRows (fun d t => MoveFunded c p pre encode d t) moveEstimate p ds groups bs}) :
    Option (List (Row c pre)) :=
  rows.map fun r => rowsOf (reads := false) (fun h e => ofMove h e) ds groups r.val r.property

end FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
