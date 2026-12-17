import FormalEVM.IR.Auto.Batch.PairLayout
import FormalEVM.IR.Auto.OffsetGuard
import FormalEVM.LP.Layout

/-! Local reads from a table indexed by two addresses. The dispatcher, address
guards, hash key, SLOAD, warming, return data and gas are checked for arbitrary
storage. Only agreement with the mathematical table requires a matching cell. -/
namespace FormalEVM.IR.Auto.Batch
open EVM DSL.Fixed FrameProof
set_option maxHeartbeats 1000000

variable {guarded : Bool} {σ : Type} {pairs : σ → Nat → Nat → Nat} {c : Bytes} {p : Bucket.Plan}
    {rows : List FixedEntry.Row} {labels tags indices : List Nat}
    {ds : List (Endpoint σ)} {d : Endpoint σ}

namespace Accounts.PairRead

def tests : List WidthGuard.Test := [⟨4,160⟩,⟨36,160⟩]

def alternatives : List (List WidthGuard.Test) := [tests,[⟨.pair 4 36,160⟩]]

def checkAt (guarded : Bool) : HeaderValidator Emit :=
  fun c p labels tag h ops =>
    p.methods.any fun m =>
      let pc := Bucket.body m.pc h.size
      let reject := GatedBucket.rejectPC p guarded
      decide (m.tag = tag) && Offset.gate c m.pc h.size reject &&
        alternatives.any fun ts =>
          Offset.widths c reject ts pc &&
          Offset.readMemory c labels ops (WidthGuard.endPC pc ts)

abbrev check := checkAt true

end Accounts.PairRead

namespace PairQuery
open Accounts.PairRead

abbrev endpoint := @PairLayout.endpoint σ

/-- Rejection and the exact physical word are unconditional. Correspondence
to the mathematical table needs agreement only at the requested entry. -/
def report (pairs : σ → Nat → Nat → Nat) : Surface.Report σ :=
  fun d a ctx i s rev data t =>
    let x := WP.words i 4
    let y := WP.words i 36
    let k := LP.limit x y
    (if x < 2^160 ∧ y < 2^160 then
      rev = false ∧ data = write 32 (s.current k) ∧ t = s.touch k
    else rev = true ∧ data = [] ∧ t = s) ∧
    ((x < 2^160 ∧ y < 2^160 → s.current k = pairs a x y) → pairs a x y < modulus →
      Surface.Agrees d a ctx i s rev data t)

def Linked (pairs : σ → Nat → Nat → Nat) (c : Bytes) (p : Bucket.Plan) (d : Endpoint σ) (guarded : Bool := true) :=
  endpoint pairs d.header.name = d ∧ Surface.ViewFor (report pairs) c p d (fun _ _ => True) guarded

def matchesSource (pairs : σ → Nat → Nat → Nat) (d : Endpoint σ) (ops : Emit) :=
  endpoint pairs d.header.name = d ∧
  ∀ (w : Nat → Nat) i e s Q, Surface.fetch s Q (LP.limit (w 4) (w 36)) →
    ReadMemory.eval w i e Q ops [] s []

private theorem admit (pairs : σ → Nat → Nat → Nat) (name : String) (a : σ) (ctx : Context) (x y : Nat)
    (fits : pairs a x y < 2^256) :
    (endpoint pairs name).admit a ctx [x,y] =
      if x < 2^160 ∧ y < 2^160 then .done {state := a, values := [pairs a x y]}
      else .fail := by
  by_cases valid : x < 2^160 ∧ y < 2^160
  · obtain ⟨hx,hy⟩ := valid
    simp [endpoint,PairLayout.endpoint,Endpoint.admit,query,Header.accepts,Header.layout,Field.layout,
      DSL.Fixed.accepts,Atom.accepts,applyArgs,Field.decode,Atom.decode,
      require,Bind.bind,Pure.pure,DSL.Fixed.Flow.bind,hx,hy,fits]
  simp [endpoint,PairLayout.endpoint,Endpoint.admit,query,Header.accepts,Header.layout,Field.layout,
    DSL.Fixed.accepts,Atom.accepts,valid]

private def wanted (pairs : σ → Nat → Nat → Nat) (d : Endpoint σ) (a : σ)
    (s : Storage.State) (i : Input) (ctx : Context) : Prop :=
    let x := WP.words i 4
    let y := WP.words i 36
    let Q := report pairs d a ctx i s
    (x < 2^160 ∧ y < 2^160 → Surface.fetch s Q (LP.limit x y)) ∧
    (¬(x < 2^160 ∧ y < 2^160) → Q true [] s)

private theorem agrees (pairs : σ → Nat → Nat → Nat) (name : String) (a : σ)
    (s : Storage.State) (i : Input) (ctx : Context) :
    wanted pairs (endpoint pairs name) a s i ctx := by
  dsimp only [wanted]
  constructor
  · intro clean
    refine ⟨?_,?_⟩
    · rw [ite_eq_left clean]; exact ⟨rfl,rfl,rfl⟩
    intro eq fits
    have ok := admit pairs name a ctx _ _ fits
    rw [ite_eq_left clean] at ok
    exact Or.inr ⟨_,LP.limit (WP.words i 4) (WP.words i 36),rfl,congrArg (write 32) (eq clean),rfl,ok⟩
  · intro dirty
    refine ⟨?_,?_⟩
    · rw [ite_eq_right dirty]; exact ⟨rfl,rfl,rfl⟩
    intro _ fits
    have ok := admit pairs name a ctx _ _ fits
    rw [ite_eq_right dirty] at ok
    exact Or.inl ⟨rfl,rfl,rfl,ok⟩

def limit (ops : Emit) := 25 * tests.length + ReadMemory.maxGas 0 ops

/-- Both the ordinary receipt and the gas certificate use this execution of
the checked read. The frame bound covers rejection of either dirty address. -/
theorem checkedBody {ops : Emit} {tag : Nat} (scan : jumpdests c = labels)
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows guarded)
    (wire : FixedEntry.tag d.header = tag)
    (checked : (Accounts.PairRead.checkAt guarded) c p labels tag d.header ops = true)
    (body : matchesSource pairs d ops) :
    ∃ m ∈ p.methods, m.tag = FixedEntry.tag d.header ∧
      Bucket.gate c m.pc d.header.size (GatedBucket.rejectPC p guarded) = true ∧
      ∀ (a : σ) (s : Storage.State) (ctx : Context) (e : Storage.Env) (i : Input),
        Surface.Entered c p d.header (Bucket.body m.pc d.header.size) i e s guarded →
        ∃ rev data t, report pairs d a ctx i s rev data t ∧
          FinishedFrom (Surface.origin guarded) c i e s (Surface.entryCost p d.header i + limit ops) rev data t := by
  simp only [Accounts.PairRead.checkAt, ← Offset.gate_eq, ← Offset.widths_eq, ← Offset.readMemory_eq,
    List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨m,mem,⟨tagged,gate⟩,ts,kind,widths,path⟩ := checked
  refine ⟨m,mem,tagged.trans wire.symm,gate,?_⟩
  intro a s ctx e i reached
  rw [limit, ← Nat.add_assoc]
  have deny := GatedBucket.deny ok.router
  have dest : GatedBucket.rejectPC p guarded ∈ jumpdests c := of_decide_eq_true (Bool.and_eq_true_iff.mp deny).2
  have pathWidth := WidthGuard.path (i := i) widths dest
  simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at kind
  have bound : WidthGuard.charge i ts ≤ 25 * tests.length :=
    Nat.le_trans (WidthGuard.charge_le i ts) (by rcases kind with rfl|rfl <;> decide)
  have accepted : ts.all (·.clean i) = true ↔ WP.words i 4 < 2^160 ∧ WP.words i 36 < 2^160 := by
    rcases kind with rfl|rfl <;> simp [tests,WidthGuard.Test.clean]
  have q := ReachedFrom.trans reached (Storage.Path.ofPure pathWidth) bound
  have answer : wanted pairs (endpoint pairs d.header.name) a s i ctx :=
    agrees pairs d.header.name a s i ctx
  rw [body.1] at answer
  simp only [accepted] at q
  by_cases clean : WP.words i 4 < 2^160 ∧ WP.words i 36 < 2^160
  · rw [ite_eq_left clean] at q
    exact ReadMemory.priced (ws := []) (Q := report pairs d a ctx i s) scan path q
      (body.2 (WP.words i) i e s (report pairs d a ctx i s) (answer.1 clean))
  · rw [ite_eq_right clean] at q
    exact ⟨_,_,_,answer.2 clean,q.abort deny (by decide)
      (Nat.add_le_add_left (Nat.le_trans (by decide : 5 ≤ 10) (ReadMemory.return_le 0 ops)) _)⟩

theorem link {ops : Emit} {tag : Nat}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows guarded)
    (header : d.header ∈ ds.map Endpoint.header) (scan : jumpdests c = labels)
    (wire : FixedEntry.tag d.header = tag)
    (checked : (Accounts.PairRead.checkAt guarded) c p labels tag d.header ops = true)
    (body : matchesSource pairs d ops) : Linked pairs c p d guarded := by
  obtain ⟨m,mem,tagged,gate,priced⟩ := checkedBody scan ok wire checked body
  refine ⟨body.1,Surface.certifyFor ok header mem tagged gate ?_⟩
  intro a s ctx e i _ reached
  exact ⟨_,priced a s ctx e i reached⟩

/-- Selection is checked against the original router and method list. Each
row must have a matching trace and an exact DSL endpoint, including its ABI. -/
theorem certifyAt {queries : List Emit} (pairs : σ → Nat → Nat → Nat)
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows guarded)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (count : (pick ds indices).length = indices.length)
    (code : verifyHeaders (Accounts.PairRead.checkAt guarded) c p labels (pick ds indices) (pick tags indices) queries = true)
    (replay : obligations (matchesSource pairs) (pick ds indices) queries) :
    ∀ d ∈ pick ds indices, Linked pairs c p d guarded :=
  (FrameProof.certifyHeaders (Accounts.PairRead.checkAt guarded) (Q := fun d => Linked pairs c p d guarded)
    ok scan wire count code replay link).2

/-- Preserve the exact guarded header claim in existing native audit reports. -/
theorem certify {queries : List Emit} (pairs : σ → Nat → Nat → Nat)
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (count : (pick ds indices).length = indices.length)
    (code : verifyHeaders Accounts.PairRead.check c p labels (pick ds indices) (pick tags indices) queries = true)
    (replay : obligations (matchesSource pairs) (pick ds indices) queries) :
    ∀ d ∈ pick ds indices, Linked pairs c p d :=
  certifyAt pairs ok scan wire count code replay

macro "replay_pair_reads" : tactic => `(tactic|
  (repeat
    apply FrameProof.addWrite
    · refine ⟨rfl, ?_⟩
      intro w i e s Q fetch
      -- Keep symbolic hash inputs opaque, including on mismatches.
      simp [Surface.fetch, LP.limit, modulus, ReadMemory.eval, EmitOp.eval, WP.Op.exec] at fetch ⊢
      with_reducible assumption
   exact True.intro))

end PairQuery
end FormalEVM.IR.Auto.Batch
