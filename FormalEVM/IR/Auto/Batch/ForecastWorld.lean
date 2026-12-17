import FormalEVM.IR.Auto.Batch.ForecastLaunch

/-! Realize the caller and its certified peers in a concrete journal.
    Inputs specify token distributions and approvals, never storage slots.
    Each independent request starts with the same post-deployment storage. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

def seeded (b : Batch) : Footprint :=
  b.certifiedTokens.flatMap fun s =>
    (Token.Cell.balance s.creator.val :: s.extra).map (s.address,·)

def storage (b : Batch) (l : Ledger) : World.Address → Nat → Nat :=
  let cells := (seeded b).map fun (t,k) => ((t,k.slot),l.val t k.key)
  fun t k => (cells.lookup (t,k)).getD 0

def consistent (b : Batch) (l : Ledger) (out : List Answer) : Bool :=
  let slots := storage b l
  let all := seeded b ++ out.flatMap (·.cells)
  !World.Calls.precompile b.client &&
    b.certifiedTokens.all (fun s =>
      decide (s.address ≠ b.client ∧ World.Calls.precompile s.address = false)) &&
    b.requests.all (fun q => decide (q.timestamp < modulus)) &&
    SlotIndex.validate (fun x => (x.1,x.2.slot)) (fun x => x.2.key)
      all (fun addr => slots addr.1 addr.2) (fun x => l.val x.1 x.2.key)

def prepared (b : Batch) (out : List Answer) : Bool :=
  match prepare b.client b.certifiedTokens with
  | some l => consistent b l out
  | none => false

def materialize {P : List Answer → Prop} (b : Batch)
    (x : Option {out : List Answer // P out}) :
    Option {out : List Answer // P out ∧ prepared b out = true} := do
  let r ← x
  if h : prepared b r.val = true then return ⟨r.val,r.property,h⟩ else none

def snapshot (c : Bytes) (b : Batch) (st : Storage.State) (l : Ledger) (q : Query) : State :=
  let slots := fun x => if x = b.client then st.current else storage b l x
  {warm := fun x => x == q.sender || x == b.client || World.Calls.precompile x
   ledger := {
    state := {timestamp := ⟨q.timestamp % modulus, Nat.mod_lt _ (by decide)⟩,
              original := slots, current := slots}
    code := fun x => if x = b.client then c else if x.val ∈ b.peers then Token.code else []}}

def direct (b : Batch) (q : Query) (gas : Nat) : World.Frame :=
  ⟨b.client,b.client,q.sender,0,q.data,gas,false⟩

def Executes (c : Bytes) (b : Batch) (st : Storage.State) (l : Ledger) (q : Query) (out : Answer) :=
  Remote.Reserve.Runs (fun gas => World.Execution.run (snapshot c b st l q) (direct b q gas))
    out.frame (fun o => o.exit = .returned (payload out.returns))

def CheckedWorld {σ : Type} (init c : Bytes) (p : Timed.Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (b : Batch) (out : List Answer) :=
  Installed init c p ctor encode b out ∧
  ∃ l, prepare b.client b.certifiedTokens = some l ∧
    All (Executes c b (state p (deploy b 0) b.args) l) b.requests out

variable {σ : Type} {init c : Bytes} {p : Timed.Plan} {ctor : Constructor σ}
    {encode : σ → List Nat} {b : Batch} {out : List Answer}
    {router : Bucket.Plan} {headers : List Header} {rows : List FixedEntry.Row}

theorem linked (entries : FixedEntry.Checked c router headers rows)
    (installed : Installed init c p ctor encode b out) (ok : prepared b out = true) :
    CheckedWorld init c p ctor encode b out := by
  refine ⟨installed,?_⟩
  obtain ⟨s,l,_,seed,mat,_,all⟩ := installed
  refine ⟨l,seed,?_⟩
  simp only [prepared,seed,consistent,Bool.and_eq_true,Bool.not_eq_true',
    List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨native,peers⟩,time⟩,bindings⟩ := ok
  have reads := (SlotIndex.validate.sound bindings).2
  let st := state p (deploy b 0) b.args
  suffices ∀ qs os, All (Guarantee c (Fits encode) b s l) qs os →
      (∀ q ∈ qs, q.timestamp < modulus) →
      (∀ x ∈ os.flatMap Answer.cells, storage b l x.1 x.2.slot = l.val x.1 x.2.key) →
      All (Executes c b st l) qs os from
    this _ _ all time fun x hx => reads x (List.mem_append_right _ hx)
  intro qs
  induction qs with
  | nil => intro os; cases os <;> exact fun h _ _ => h
  | cons q qs ih =>
    intro os h tm matched
    cases os with
    | nil => exact h
    | cons o os =>
      obtain ⟨⟨hdr,_,_,_,_,run⟩,tail⟩ := h
      refine ⟨?_,ih os tail (fun a m => tm a (List.mem_cons_of_mem _ m))
        fun x hx => matched x (List.mem_append_right _ hx)⟩
      let j := snapshot c b st l q
      have img : j.ledger.code b.client = c := by simp [j,snapshot]
      refine run j (direct b q 0) rfl rfl ?_ img native ?_ ?_ ?_ (by change 0 + 1 ≤ 1024; decide)
      · simp [Surface.message,direct,j,snapshot,Nat.mod_eq_of_lt (tm q (by simp))]
      · refine ⟨rfl,fun _ => rfl,fun _ => ⟨GatedBucket.rejectPC router,?_⟩⟩
        change Gate.Installed (j.ledger.code b.client) _
        rw [img]
        exact GatedBucket.installed entries.router
      · apply Exact.fits
        simpa [Exact,project,j,snapshot,direct,st] using mat
      · intro t mem
        obtain ⟨a,ha,eq⟩ := List.mem_map.mp mem
        have eq' : a.address = t := Fin.ext eq
        have valid := peers a ha
        rw [eq'] at valid
        refine ⟨valid.1,valid.2,?_,l.property t,?_⟩
        · change t.val ∈ b.peers at mem
          simp [j,snapshot,valid.1,mem]
        · intro k hk
          simpa [Token.Cell.Matches,project,j,snapshot,valid.1] using
            matched (t,k) (List.mem_append_left _ hk)

end FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
