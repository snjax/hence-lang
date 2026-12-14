import FormalEVM.IR.Auto.FrameLink

namespace FormalEVM.IR.Auto.FrameProof.WidthGuard
open EVM DSL.Fixed World.Execution
set_option maxHeartbeats 2000000

/-- Calldata byte offset and admissible bit width. Order matters for the
gas charged on early rejection. -/
structure Test where
  offset : Nat
  width : Nat

def Test.clean (t : Test) (i : Input) :=
  decide (WP.words i t.offset < 2^t.width)

def Test.scan (t : Test) (c : Bytes) (pc dst : Nat) :=
  Region.sees c pc [.lit 1 t.offset,.op 53,.lit 1 t.width,.op 28,.lit 1 dst,.op 87]

def scan (c : Bytes) (dst : Nat) : List Test → Nat → Bool
  | [], _ => true
  | t::ts, pc => t.scan c pc dst && scan c dst ts (pc+9)

def charge (i : Input) : List Test → Nat
  | [] => 0
  | t::ts => 25 + if t.clean i then charge i ts else 0

def endPC (pc : Nat) (ts : List Test) := pc + 9*ts.length

variable {c : Bytes} {pc dst : Nat} {i : Input} {t : Test} {ts : List Test}

theorem Test.path (ok : t.scan c pc dst = true) (dest : dst ∈ jumpdests c) :
    EVM.Path c i ⟨pc,[],[]⟩ 25 ⟨if t.clean i then pc+9 else dst,[],[]⟩ := by
  simp only [Test.scan, Region.sees, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨a,v⟩,b,⟨d,w⟩,e,⟨f,u⟩,g,_⟩ := ok
  refine EVM.Path.first (Proof.Steps.push1 a v) (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨pc+3,[WP.words i t.offset],[]⟩) ?_ (by simp) ?_
  · simp only [EVM.step,b,WP.words]
  refine EVM.Path.first (Proof.Steps.push1 d w) (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨pc+6,[WP.words i t.offset >>> t.width],[]⟩) ?_ (by simp) ?_
  · simp only [EVM.step,e]
  refine EVM.Path.first (Proof.Steps.push1 f u) (by simp) ?_
  refine EVM.Path.first (Proof.Steps.conditional g dest) (by simp) ?_
  simp only [clean,Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt
    (Nat.pow_pos (show 0 < 2 by decide)),decide_eq_true_eq]
  exact .refl _

theorem path (ok : scan c dst ts pc = true) (dest : dst ∈ jumpdests c) :
    EVM.Path c i ⟨pc,[],[]⟩ (charge i ts)
      ⟨if ts.all (·.clean i) then endPC pc ts else dst,[],[]⟩ := by
  induction ts generalizing pc with
  | nil => exact .refl _
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    have first := Test.path (i := i) head dest
    cases pass : t.clean i
    · simpa only [pass,charge,List.all_cons,Bool.false_and,Bool.false_eq_true,↓reduceIte,
        Nat.add_zero] using first
    · simp only [pass,↓reduceIte] at first
      have eq : endPC pc (t::ts) = endPC (pc+9) ts := by simp [endPC,Nat.mul_add]; omega
      simp only [charge,pass,↓reduceIte,List.all_cons,Bool.true_and,eq]
      exact first.trans (ih tail)

variable {p : Bucket.Plan} {h : Header} {j : State} {f : World.Frame}
    {hs : List Header} {rows : List FixedEntry.Row} {m : Bucket.Method}

def accepted (h : Header) (i : Input) := h.accepts (Surface.params h i)

def Faithful (h : Header) (ts : List Test) :=
  ∀ i, ts.all (·.clean i) = accepted h i

def refused (j : State) (f : World.Frame) (cost : Nat) :=
  if f.gas < cost + 5 then some (⟨j,.exception,0,[]⟩ : Outcome)
  else some ⟨j,.reverted [],f.gas - (cost + 5),[]⟩

/-- Size and call value are checked first. The width tests then either
reach the lock with an empty stack, or the first failure takes the shared
revert branch, including for static frames. -/
theorem route (ok : FixedEntry.Checked c p hs rows)
    (code : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (mem : m ∈ p.methods) (gate : Bucket.gate c m.pc h.size (GatedBucket.rejectPC p) = true)
    (hit : Region.sig (World.Pure.input f) = m.tag) (allow : Region.allowed h.size (World.Pure.input f))
    (valid : scan c (GatedBucket.rejectPC p) ts (Bucket.body m.pc h.size) = true)
    (same : Faithful h ts) :
    let amount := charge (World.Pure.input f) ts
    if accepted h (World.Pure.input f) then
      Prefix p h (endPC (Bucket.body m.pc h.size) ts) j f amount
    else run j f = refused j f (FixedEntry.fee p f h + amount) := by
  have chosen := (GatedBucket.selected ok.router).mpr ⟨mem,hit⟩
  have pre := (GatedBucket.enter ok.router mem hit).trans
    (Bucket.guarded (tag := m.tag) gate (GatedBucket.deny ok.router)
      (GatedBucket.longEnough ok.router chosen))
  simp only [allow,↓reduceIte] at pre
  have dest := of_decide_eq_true (Bool.and_eq_true_iff.mp (GatedBucket.deny ok.router)).2
  have full := pre.trans (path valid dest)
  rw [same _] at full
  dsimp only
  split
  next clean =>
    rw [ite_eq_left clean] at full
    intro gas
    have result := GatedBucket.prepend (f := {f with gas}) ok.router code free full
    rw [← Nat.add_assoc] at result
    exact result
  next bad =>
    rw [ite_eq_right bad] at full
    have deny := (GatedBucket.installed ok.router).deny
    have tail := deny.path (World.Pure.input f) [] [] (by decide)
    have whole := GatedBucket.prepend ok.router code free (full.trans tail)
    rw [← Nat.add_assoc,← Nat.add_assoc 115] at whole
    simp only [World.Execution.run,native,Bool.false_eq_true,↓reduceIte,refused]
    split
    · exact whole.low (by assumption) j
    next enough =>
      refine Eq.trans (whole.paid (Nat.le_of_not_lt enough) j) ?_
      let q := next (start j f) (FixedEntry.fee p f h + charge (World.Pure.input f) ts + 5)
        ⟨GatedBucket.rejectPC p+3,[0,0],[]⟩ j
      have done : EVM.step (image q) (World.Pure.input q.env) q.cpu = .halt 0 true [] := by
        change EVM.step (j.ledger.code f.codeAt) _ ⟨GatedBucket.rejectPC p+3,[0,0],[]⟩ = _
        simp only [code,EVM.step,deny.revert]
        rfl
      exact halt (halt_pure (p := q) done (Nat.zero_le _)) j


