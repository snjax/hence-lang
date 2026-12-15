import FormalEVM.IR.Auto.ReadMemory
import FormalEVM.IR.Auto.Batch.AccountTransfers

namespace FormalEVM.IR.Auto.Batch.Accounts
open EVM DSL.Fixed FrameProof
set_option maxHeartbeats 1000000

variable {σ : Type} {cols : Columns σ} {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels : List Nat} {ds : List (Endpoint σ)} {d : Endpoint σ}

def pairView (d : Endpoint σ) := d.header.view && d.header.inputs.length == 2

def pairEndpoint (cols : Columns σ) (name : String) : Endpoint σ :=
  query name [.scalar .address,.scalar .address] .uint
    (fun a _ x y => show DSL.Fixed.Flow Nat from pure (cols.limits a x y))

/-- Rejection and the exact physical word are unconditional. Correspondence
to the mathematical table needs agreement only at the requested entry. -/
def pairResult (cols : Columns σ) : Surface.Report σ :=
  fun d a ctx i s rev data t =>
    let x := WP.words i 4
    let y := WP.words i 36
    let k := LP.limit x y
    (if x < 2^160 ∧ y < 2^160 then
      rev = false ∧ data = write 32 (s.current k) ∧ t = s.touch k
    else rev = true ∧ data = [] ∧ t = s) ∧
    (s.current k = cols.limits a x y → cols.limits a x y < modulus →
      Surface.Agrees d a ctx i s rev data t)

def Reader (cols : Columns σ) (c : Bytes) (p : Bucket.Plan) (d : Endpoint σ) :=
  Surface.View c p d (Ready cols) ∨
  (pairEndpoint cols d.header.name = d ∧ Surface.ViewFor (pairResult cols) c p d (Ready cols))

namespace PairRead

def tests : List WidthGuard.Test := [⟨4,160⟩,⟨36,160⟩]

def check : HeaderValidator Emit :=
  fun c p labels tag h ops =>
    p.methods.any fun m =>
      let pc := Bucket.body m.pc h.size
      let reject := GatedBucket.rejectPC p
      decide (m.tag = tag) && Offset.gate c m.pc h.size reject &&
        Offset.widths c reject tests pc &&
        Offset.readMemory c labels ops (WidthGuard.endPC pc tests)

def matchesSource (cols : Columns σ) (d : Endpoint σ) (ops : Emit) :=
  pairEndpoint cols d.header.name = d ∧
  ∀ (w : Nat → Nat) i e s Q, Surface.fetch s Q (LP.limit (w 4) (w 36)) →
    ReadMemory.eval w i e Q ops [] s []

private theorem admit (cols : Columns σ) (name : String) (a : σ) (ctx : Context) (x y : Nat)
    (fits : cols.limits a x y < 2^256) :
    (pairEndpoint cols name).admit a ctx [x,y] =
      if x < 2^160 ∧ y < 2^160 then .done {state := a, values := [cols.limits a x y]}
      else .fail := by
  by_cases valid : x < 2^160 ∧ y < 2^160
  · obtain ⟨hx,hy⟩ := valid
    simp [pairEndpoint,Endpoint.admit,query,Header.accepts,Header.layout,Field.layout,
      DSL.Fixed.accepts,Atom.accepts,applyArgs,Field.decode,Atom.decode,
      require,Bind.bind,Pure.pure,DSL.Fixed.Flow.bind,hx,hy,fits]
  simp [pairEndpoint,Endpoint.admit,query,Header.accepts,Header.layout,Field.layout,
    DSL.Fixed.accepts,Atom.accepts,valid]

private def wanted (cols : Columns σ) (d : Endpoint σ) (a : σ) (s : Storage.State) (i : Input) (ctx : Context) : Prop :=
    let x := WP.words i 4
    let y := WP.words i 36
    let Q := pairResult cols d a ctx i s
    (x < 2^160 ∧ y < 2^160 → Surface.fetch s Q (LP.limit x y)) ∧
    (¬(x < 2^160 ∧ y < 2^160) → Q true [] s)

private theorem agrees (cols : Columns σ) (name : String) (a : σ) (s : Storage.State) (i : Input) (ctx : Context) :
    wanted cols (pairEndpoint cols name) a s i ctx := by
  dsimp only [wanted]
  constructor
  · intro clean
    refine ⟨?_,?_⟩
    · rw [ite_eq_left clean]; exact ⟨rfl,rfl,rfl⟩
    intro eq fits
    have ok := admit cols name a ctx _ _ fits
    rw [ite_eq_left clean] at ok
    exact Or.inr ⟨_,LP.limit (WP.words i 4) (WP.words i 36),rfl,congrArg (write 32) eq,rfl,ok⟩
  · intro dirty
    refine ⟨?_,?_⟩
    · rw [ite_eq_right dirty]; exact ⟨rfl,rfl,rfl⟩
    intro _ fits
    have ok := admit cols name a ctx _ _ fits
    rw [ite_eq_right dirty] at ok
    exact Or.inl ⟨rfl,rfl,rfl,ok⟩

theorem link {ops : Emit} {tag : Nat}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (header : d.header ∈ ds.map Endpoint.header) (_ : jumpdests c = labels)
    (wire : FixedEntry.tag d.header = tag)
    (checked : check c p labels tag d.header ops = true)
    (body : matchesSource cols d ops) : Reader cols c p d := by
  simp only [check, ← Offset.gate_eq, ← Offset.widths_eq, ← Offset.readMemory_eq,
    List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨m,mem,⟨⟨tagged,gate⟩,widths⟩,path⟩ := checked
  right
  constructor
  · exact body.1
  apply Surface.certifyFor ok header mem (tagged.trans wire.symm) gate
  intro a s ctx e i _ reached
  have deny := GatedBucket.deny ok.router
  have dest : GatedBucket.rejectPC p ∈ jumpdests c := of_decide_eq_true (Bool.and_eq_true_iff.mp deny).2
  have pathWidth := WidthGuard.path (i := i) (ts := tests) widths dest
  have q := ReachedFrom.fixed reached (Storage.Path.ofPure pathWidth)
  have answer : wanted cols (pairEndpoint cols d.header.name) a s i ctx :=
    PairRead.agrees cols d.header.name a s i ctx
  rw [body.1] at answer
  simp only [tests,List.all_cons,List.all_nil,WidthGuard.Test.clean,
    Bool.and_eq_true,decide_eq_true_eq,and_true] at q
  by_cases clean : WP.words i 4 < 2^160 ∧ WP.words i 36 < 2^160
  · rw [ite_eq_left clean] at q
    exact ReadMemory.sound (ws := []) (Q := pairResult cols d a ctx i s) path q
      (body.2 (WP.words i) i e s (pairResult cols d a ctx i s) (answer.1 clean))
  · rw [ite_eq_right clean] at q
    exact ⟨_,_,_,_,answer.2 clean,q.abort deny (by decide) (Nat.le_refl _)⟩

macro "replay_pair_reads" : tactic => `(tactic|
  (repeat
    apply FrameProof.addWrite
    · refine ⟨rfl, ?_⟩
      intro w i e s Q fetch
      -- Keep symbolic hash inputs opaque, including on mismatches.
      simp [Surface.fetch, LP.limit, modulus, ReadMemory.eval, EmitOp.eval, WP.Op.exec] at fetch ⊢
      with_reducible assumption
   exact True.intro))

end PairRead
end FormalEVM.IR.Auto.Batch.Accounts
