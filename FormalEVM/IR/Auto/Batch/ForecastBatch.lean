import FormalEVM.IR.Auto.Batch.ForecastBound

/-! Independent calls to the same post-constructor state. No success bit,
    result words, child transcripts or gas numbers are read from the input. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

structure Query where
  sender : World.Address
  data : Bytes
  timestamp : Nat

structure Batch where
  client : World.Address
  creator : World.Address
  args : List Nat
  timestamp : Nat
  certifiedTokens : List TokenSeed.Seed
  requests : List Query

def Batch.peers (b : Batch) := b.certifiedTokens.map (·.address.val)
def Batch.start (b : Batch) (ctor : Constructor σ) :=
  ctor.init ⟨b.creator.val,b.client.val,b.timestamp⟩ b.args

structure Answer where
  signature : String
  frame : Nat
  returns : List Nat
  requests : List String
  cells : Footprint

variable {σ : Type} {c : Bytes} {pre : σ → Storage.State → Prop} {b : Batch}

def Guarantee (c : Bytes) (pre : σ → Storage.State → Prop) (b : Batch)
    (a : σ) (l : Ledger) (q : Query) (out : Answer) :=
  ∃ hdr : Header, out.signature = hdr.canonical ∧
    Region.sig ⟨q.data,0⟩ = FixedEntry.tag hdr ∧ Region.allowed hdr.size ⟨q.data,0⟩ ∧
    separated out.cells = true ∧
    ∀ (j : State) (f : World.Frame),
      f.owner = b.client → World.Pure.input f = ⟨q.data,0⟩ →
      Surface.message j f = ⟨q.sender.val,b.client.val,q.timestamp⟩ →
      j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
      Remote.Ready j f (!hdr.view) → pre a (project j f.owner) →
      Ready (listed b.peers) (keys out.cells) f.owner j l.val → j.depth + 1 ≤ 1024 →
      Remote.Reserve.Runs (fun gas => World.Execution.run j {f with gas}) out.frame
        (fun o => o.exit = .returned (payload out.returns))

def solve (b : Batch) (a : σ) (l : Ledger) (q : Query) (row : Row c pre) :
    Option {out : Answer // Guarantee c pre b a l q out} := do
  let d := row.endpoint
  let i : Input := ⟨q.data,0⟩
  if entry : Region.sig i = FixedEntry.tag d.header ∧ Region.allowed d.header.size i ∧
      b.client.val ≠ 0 ∧ (row.reads = false → d.header.view = false) then
    let args := Surface.params d.header i
    guard (d.header.accepts args)
    let prog := d.admit a ⟨q.sender.val,b.client.val,q.timestamp⟩ args
    let pred ← predict b.peers b.client row.reads l row.schedule prog
    guard (accepts (d.header.outputs.flatMap Field.layout) pred.result.values)
    if sep : separated pred.cells = true then
      return ⟨⟨d.header.canonical,row.frame,pred.result.values,row.schedule.map (·.canonical),pred.cells⟩, by
        refine ⟨d.header,rfl,entry.1,entry.2.1,sep,?_⟩
        intro j f owner input msg img native ready rep peers depth
        have run := @row.proof j f a b.peers l
        unfold Remote.program at run
        rw [input,msg,owner] at run
        rw [owner] at rep peers ⊢
        have mode : (if row.reads then !row.endpoint.header.view else true) = !d.header.view := by
          cases eq : row.reads
          · simp [entry.2.2.2 eq]
          · rfl
        rw [mode] at run
        exact run pred img native entry.1 entry.2.1 ready rep peers depth entry.2.2.1 sep⟩
    else none
  else none

def All (P : Query → Answer → Prop) : List Query → List Answer → Prop
  | [], [] => True
  | q::qs, a::as => P q a ∧ All P qs as
  | _, _ => False

def solveAll (rows : List (Row c pre)) (b : Batch) (s : σ) (l : Ledger) :
    (qs : List Query) → Option {out : List Answer // All (Guarantee c pre b s l) qs out}
  | [] => some ⟨[],True.intro⟩
  | q::qs => do
    guard (q.timestamp < 2^256)
    let [row] := rows.filter (fun row => Region.sig ⟨q.data,0⟩ == FixedEntry.tag row.endpoint.header)
      | none
    let head ← solve b s l q row
    let tail ← solveAll rows b s l qs
    return ⟨head.val::tail.val, head.property,tail.property⟩

def Proven (c : Bytes) (pre : σ → Storage.State → Prop) (ctor : Constructor σ)
    (b : Batch) (out : List Answer) :=
  ∃ s l, b.start ctor = .done s ∧ prepare b.client b.certifiedTokens = some l ∧
    All (Guarantee c pre b s l) b.requests out

def certify (ctor : Constructor σ) (b : Batch) (reads moves : Option (List (Row c pre))) :
    Option {out : List Answer // Proven c pre ctor b out} := do
  guard (!b.requests.isEmpty && b.timestamp < 2^256)
  guard (accepts (ctor.inputs.flatMap Field.layout) b.args)
  let table := (← reads) ++ (← moves)
  match init : b.start ctor, seed : prepare b.client b.certifiedTokens with
  | .done s, some l =>
    let result ← solveAll table b s l b.requests
    return ⟨result.val,s,l,init,seed,result.property⟩
  | _, _ => none

theorem extract {α : Type} {P : List α → Prop} (x : Option {xs : List α // P xs})
    (ok : x.isSome = true) : P ((x.map Subtype.val).getD []) := by
  obtain ⟨r,rfl⟩ := Option.isSome_iff_exists.mp ok
  exact r.property

end FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
