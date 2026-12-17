import FormalEVM.IR.BucketHead
import FormalEVM.IR.CompactSize

namespace FormalEVM.IR.Bucket
open EVM Region
set_option maxHeartbeats 700000

structure Method where
  tag : Nat
  pc : Nat
  deriving Repr, DecidableEq

/-- Selector encodings for the transient-gated entry point. The plain
router continues to use indexed dispatch only. -/
inductive Encoding
  | indexed | linear8 | linear16 | absolute
  | packed (plain : List Nat)
  /-- Absolute table routing selected padded tags straight to a sized ABI gate. -/
  | sizedAbsolute (merged : List Nat)
  deriving Repr, DecidableEq

structure Plan where
  mode : Mode
  methods : List Method
  fallback : Option Nat := none
  encoding : Encoding := .indexed
  deriving Repr

/-- Only the 4-byte selector is decoded in this stage. The method retains
    the selector on its stack for a uniform continuation. -/
def select (p : Plan) (i : Input) := lookup Method.tag (sig i) p.methods
def group (p : Plan) (k : Nat) :=
  p.methods.filter fun m => decide (p.mode.index m.tag = k)

def miss := 48
def rejectPC (p : Plan) := if p.fallback.isSome then miss+7 else miss

def absent (p : Plan) (i : Input) :=
  if i.data.length = 0 then p.fallback.getD (rejectPC p) else rejectPC p

def target (p : Plan) (i : Input) := ((select p i).map Method.pc).getD (absent p i)

def validMiss (c : Bytes) (p : Plan) :=
  decide (miss ∈ jumpdests c) && reject c (rejectPC p) &&
  match p.fallback with
  | none => true
  | some f => sees c miss [.op 0x5b,.op 0x36,.op 0x15,.lit 2 f,.op 0x57] && decide (f ∈ jumpdests c)

def validGroup (c : Bytes) (p : Plan) (k : Nat) :=
  let a := entry c k
  let ms := group p k
  let last := a + 1 + 11 * ms.length
  decide (a ∈ jumpdests c) &&
  if ms.isEmpty then decide (a = miss)
  else dispatch Method.tag Method.pc c last (a+1) ms && sees c last [.lit 1 miss,.op 0x56]

def outputs (p : Plan) := rejectPC p :: (p.fallback.toList ++ p.methods.map Method.pc)

def check (c : Bytes) (p : Plan) :=
  head c p.mode && validMiss c p &&
  (List.range 32).all (validGroup c p) &&
  p.methods.all (fun m => decide (m.tag % 256 ≠ 0)) &&
  decide ((p.methods.map Method.tag).Nodup ∧ (outputs p).Nodup)

def missCost (p : Plan) := if p.fallback.isSome then 19 else 0

def groupCost (p : Plan) (i : Input) (ms : List Method) :=
  let extra := if ms.isEmpty then 0 else 1
  let exitFee := if ms.isEmpty then 0 else 11
  extra + charge Method.tag (sig i) ms +
    if (lookup Method.tag (sig i) ms).isSome then 0 else exitFee + missCost p

def cost (p : Plan) (i : Input) :=
  p.mode.cost + groupCost p i (group p (p.mode.index (sig i)))

variable {c : Bytes} {p : Plan} {i : Input}

private theorem noMatch (op : validMiss c p = true) :
    Path c i ⟨miss,[sig i],[]⟩ (missCost p) ⟨absent p i,[sig i],[]⟩ := by
  have code := (Bool.and_eq_true_iff.mp op).2
  cases h : p.fallback with
  | none =>
    simp only [missCost,absent,rejectPC,h,Option.isSome_none,Option.getD_none,
      Bool.false_eq_true,↓reduceIte,ite_self]
    exact .refl _
  | some f =>
    simp only [h,sees,Bool.and_eq_true,decide_eq_true_eq] at code
    obtain ⟨⟨a,b,d,⟨e,v⟩,j,_⟩,ok⟩ := code
    simp only [missCost,absent,rejectPC,h,Option.isSome_some,Option.getD_some,↓reduceIte]
    refine Path.first (g := 1) (b := ⟨miss+1,[sig i],[]⟩) ?_ (by simp) ?_
    · simp only [step,a]
    refine Path.first (g := 2) (b := ⟨miss+2,[i.data.length,sig i],[]⟩) ?_ (by simp) ?_
    · simp only [step,b]
    refine Path.first (g := 3) (b := ⟨miss+3,[flag (i.data.length = 0),sig i],[]⟩) ?_ (by simp) ?_
    · simp only [step,d]
    refine Path.first (push2 e v) (by simp) ?_
    refine Path.first (Proof.Steps.conditional j ok) (by simp) ?_
    by_cases empty : i.data.length = 0 <;> simp [flag,empty] <;> exact .refl _

private theorem skip {pc : Nat} (op : sees c pc [.lit 1 miss,.op 0x56] = true)
    (valid : validMiss c p = true) :
    Path c i ⟨pc,[sig i],[]⟩ (11 + missCost p) ⟨absent p i,[sig i],[]⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at op
  obtain ⟨⟨a,v⟩,j,_⟩ := op
  have good : miss ∈ jumpdests c :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  refine Path.trans (cost := 11) ?_ (noMatch valid)
  refine Path.first (Proof.Steps.push1 a v) (by simp) ?_
  refine Path.first (g := 8) (b := ⟨miss,[sig i],[]⟩) ?_ (by simp) (.refl _)
  simp only [step,j,ite_eq_left good]

private theorem follow {k : Nat} (valid : validMiss c p = true) (op : validGroup c p k = true) :
    Path c i ⟨entry c k,[sig i],[]⟩ (groupCost p i (group p k))
      ⟨((lookup Method.tag (sig i) (group p k)).map Method.pc).getD (absent p i),[sig i],[]⟩ := by
  obtain ⟨good,code⟩ := Bool.and_eq_true_iff.mp op
  by_cases empty : (group p k).isEmpty = true
  · rw [ite_eq_left empty,decide_eq_true_eq] at code
    rw [List.isEmpty_iff.mp empty,code]
    simpa [groupCost,charge,lookup] using (noMatch (i := i) valid)
  · rw [ite_eq_right empty] at code
    obtain ⟨arms,last⟩ := Bool.and_eq_true_iff.mp code
    have here := Compact.atJumpdest (x := sig i) (i := i) (of_decide_eq_true good)
    have path := here.trans (Region.route Method.tag Method.pc (group p k) arms)
    cases found : lookup Method.tag (sig i) (group p k) with
    | none =>
      simp only [groupCost,empty,found,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      rw [found] at path
      exact path.trans (skip last valid)
    | some m =>
      simp only [groupCost,empty,found,Option.isSome_some,↓reduceIte,Nat.add_zero]
      rw [found] at path
      exact path

private theorem exactGroup (p : Plan) (i : Input) :
    lookup Method.tag (sig i) (group p (p.mode.index (sig i))) = select p i := by
  rw [group,lookup,List.find?_filter,select,lookup]
  congr 1
  funext m
  by_cases eq : sig i = m.tag <;> simp [eq]

/-- Only selection and the jump into the next block. A zero-padded
    short selector may reach a live arm. The second stage must reject
    that case before interpreting any arguments or executing a body. -/
def prefixOK (c : Bytes) (p : Plan) :=
  head c p.mode && validMiss c p && (List.range 32).all (validGroup c p)

theorem routePrefix (i : Input) (ok : prefixOK c p = true) :
    Path c i {} (cost p i) ⟨target p i,[sig i],[]⟩ := by
  simp only [prefixOK,Bool.and_eq_true] at ok
  obtain ⟨⟨a,b⟩,groups⟩ := ok
  have arm := List.all_eq_true.mp groups _ (List.mem_range.mpr (bound i a))
  have dest := of_decide_eq_true (Bool.and_eq_true_iff.mp arm).1
  have tail := follow (i := i) b arm
  rw [exactGroup] at tail
  exact (arrive a dest).trans tail

/-- Complete first-stage path over the final bytes and actual jump destinations.
    No body semantics, address checks or callvalue conditions are assumed. -/
theorem route (i : Input) (ok : check c p = true) :
    Path c i {} (cost p i) ⟨target p i,[sig i],[]⟩ := by
  exact routePrefix i (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

end FormalEVM.IR.Bucket
