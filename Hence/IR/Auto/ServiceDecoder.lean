import Hence.IR.Auto.ServiceAdmission
import Hence.IR.Auto.ServiceEarlyBody

/-! Continue a verified ABI entry through a service's narrow word checks.
    Some implementations validate several addresses together, others stop
    at the first dirty word. Interleaved pure guards must match the
    source prefix. A call or write ends this prefix. -/
namespace Hence.IR.Auto.ServiceReplay
open DSL.Service EVM World.Execution ServiceRoute

inductive Guard
  | nonzero (i : Nat)
  | notSelf (i : Nat)
  | after (i : Nat)
  | until (i : Nat)
  | positive (i : Nat)
  | value
  /-- A literal endpoint on a decoded argument, or on CALLVALUE for none.
      Keep both direction and strictness as written in the source. -/
  | bound (index : Option Nat) (lower strict : Bool) (amount : Nat)
  deriving DecidableEq

def arg (d : Snapshot) (i : Nat) := EVM.read 32 (d.input.data.drop (4+32*i))

def Guard.holds (d : Snapshot) : Guard → Prop
  | .nonzero i => arg d i ≠ 0
  | .notSelf i => arg d i ≠ d.owner
  | .after i => d.time < arg d i
  | .until i => d.time ≤ arg d i
  | .positive i => 0 < arg d i
  | .value => 0 < d.input.value
  | .bound i lower strict n =>
    let x := match i with | none => d.input.value | some j => arg d j
    let a := if lower then n else x
    let b := if lower then x else n
    if strict then a < b else a ≤ b

def passes (d : Snapshot) : List Guard → Prop
  | [] => True
  | g::gs => g.holds d ∧ passes d gs

def Guard.clause : Guard → DSL.Expr
  | .nonzero i => .ne (.arg i) (.addr 0)
  | .notSelf i => .ne (.arg i) (.scalar "$self")
  | .after i => .lt (.scalar "$timestamp") (.arg i)
  | .until i => .le (.scalar "$timestamp") (.arg i)
  | .positive i => .lt (.lit 0) (.arg i)
  | .value => .lt (.lit 0) (.scalar "$value")
  | .bound i lower strict n =>
    let x := match i with | none => DSL.Expr.scalar "$value" | some j => .arg j
    let a := if lower then .lit n else x
    let b := if lower then x else .lit n
    if strict then .lt a b else .le a b

def Guard.demand (g : Guard) : DSL.Service.Action := .rule ⟨[], .require g.clause none⟩ none

def totalCheck (arity : Nat) : DSL.Service.Action → Bool
  | .rule ⟨[],.check .sender⟩ none => true
  | .rule ⟨[],.check (.arg i)⟩ none => decide (i < arity)
  | _ => false

structure Decoder where
  name : String
  types : List DSL.Ty
  start : Nat
  finish : Nat
  guards : List Guard

def Decoder.link (r : Decoder) (p : Program) (h : Header) (e : Endpoint) : Bool :=
  decide (r.name = e.name ∧ r.types = e.types ∧ r.start = h.body) &&
  if r.guards.isEmpty then true else
    match p.method r.name with
    | none => false
    | some m =>
      -- The decoder can discharge any subset of the initial conjunction.
      -- The matching service checks the complete schedule separately.
      decide (r.guards.map Guard.demand ⊆ Conjunction.initial m.body)

def Decoder.extra (r : Decoder) (d : Snapshot) : Prop := passes d r.guards

def fits (ts : List DSL.Ty) (i : Input) :=
  ((ts.zip (values i.data 4 ts.length)).all fun (t,n) => t.fits n) = true

def Reach (c : Bytes) (d : Snapshot) (a : EVM.Frame) (pc : Nat) (mem : Bytes := []) :=
  ∃ (g : Nat) (xs : List Nat), xs.length ≤ 1022 ∧ ReadPath c d a g ⟨pc,xs,mem⟩

theorem Reach.step {c d a g b pc mem} (h : ReadPath c d a g b) (k : Reach c d b pc mem) :
    Reach c d a pc mem := by
  obtain ⟨t,xs,room,post⟩ := k
  exact ⟨g+t,xs,room,h.trans post⟩

theorem Reach.done {c d pc mem} {stack : List Nat} (room : stack.length ≤ 1022) : Reach c d ⟨pc,stack,mem⟩ pc mem :=
  ⟨0,stack,room,ReadPath.refl _⟩

theorem narrow (x : Nat) : x >>> 160 = 0 ↔ x < 2^160 := by
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide)]

theorem full (bs : Bytes) : EVM.read 32 bs < 2^256 := read_lt 32 bs

instance (ts : List DSL.Ty) (i : Input) : Decidable (fits ts i) := by unfold fits; infer_instance
instance (d : Snapshot) (g : Guard) : Decidable (g.holds d) := by
  cases g
  case bound _ _ strict _ => cases strict <;> simp only [Guard.holds, ↓reduceIte, Bool.false_eq_true] <;> infer_instance
  all_goals simp only [Guard.holds] <;> infer_instance

instance decidePasses (d : Snapshot) (gs : List Guard) : Decidable (passes d gs) :=
  match gs with
  | [] => isTrue trivial
  | g :: more =>
    let _ := decidePasses d more
    inferInstanceAs (Decidable (g.holds d ∧ passes d more))

instance (r : Decoder) (d : Snapshot) : Decidable (r.extra d) :=
  decidePasses d r.guards

open scoped Classical in
noncomputable def CheckedPath (code : Bytes) (d : Snapshot) (a : EVM.Frame) (ok : Prop)
    (finish reject : Nat) (stack : List Nat) (mem : Bytes := []) :=
  if ok then ∃ gas, ReadPath code d a gas ⟨finish,stack,mem⟩
  else Reach code d a reject mem

namespace CheckedPath
variable {c : Bytes} {d : Snapshot} {a b : EVM.Frame} {ok : Prop}
  {g pc reject y : Nat} {xs ys : List Nat} {mem : Bytes}

theorem step (p : ReadPath c d a g b)
    (q : CheckedPath c d b ok pc reject xs mem) : CheckedPath c d a ok pc reject xs mem := by
  unfold CheckedPath at *
  split at q <;> rename_i h
  · obtain ⟨_,rest⟩ := q
    exact (ite_eq_left h).mpr ⟨_,p.trans rest⟩
  · exact (ite_eq_right h).mpr (Reach.step p q)

theorem fork {test : Prop} [Decidable test]
    (short : ys.length ≤ 1022) (must : ok → test)
    (cont : test → CheckedPath c d ⟨y,ys,mem⟩ ok pc reject xs mem) :
    CheckedPath c d ⟨if test then y else reject,ys,mem⟩ ok pc reject xs mem := by
  split
  · exact cont ‹_›
  · rename_i h
    unfold CheckedPath
    rw [ite_eq_right (mt must h)]
    exact Reach.done short

theorem done (pass : ok) : CheckedPath c d ⟨pc,xs,mem⟩ ok pc reject xs mem := by
  unfold CheckedPath
  rw [ite_eq_left pass]
  exact ⟨0,ReadPath.refl _⟩

end CheckedPath

theorem CheckedPath.reach {c d a pc bad xs mem} {ok : Prop} [Decidable ok]
    (p : CheckedPath c d a ok pc bad xs mem) (width : xs.length ≤ 1022) :
    Reach c d a (if ok then pc else bad) mem := by
  unfold CheckedPath at p
  split
  next success =>
    obtain ⟨gas,path⟩ := (ite_eq_left success).mp p
    exact ⟨gas,xs,width,path⟩
  next denied => exact (ite_eq_right denied).mp p

def Decoder.Checked (r : Decoder) (c : Bytes) (bad : Nat) : Prop :=
  ∀ d : Snapshot, Reach c d ⟨r.start,[],[]⟩
    (if fits r.types d.input ∧ r.extra d then r.finish else bad)

def decoders (raw : List Nat) (deps : Imports) (hs : List Header) (rs : List Decoder) : Bool :=
  match parse raw deps with
  | .error _ => false
  | .ok p => decide (rs.length = hs.length ∧ (rs.map Decoder.name).Nodup) &&
      hs.all fun h => p.endpoints.all fun e =>
        h.name != e.name || rs.any fun r => r.link p h e

structure Decoding (raw : List Nat) (deps : Imports) (code : Bytes)
    (q : Bucket.Plan) (ts : Targets) (receiver : Nat) (hs : List Header) (rs : List Decoder) : Prop where
  admission : Admission raw deps code q ts receiver hs
  linked : decoders raw deps hs rs = true
  distinct : rs.all (fun r => decide (r.finish ≠ GatedBucket.rejectPC q ∧ r.finish < code.length)) = true
  paths : ∀ r ∈ rs, r.Checked code (GatedBucket.rejectPC q)

/-- Starting at the unlocked router, all matched calldata reach the method
    continuation exactly under the parsed static decoder, payment rule and
    declared early guards. The continuation's own code is a separate goal. -/
theorem Decoding.enter {raw : List Nat} {deps : Imports} {code : Bytes}
    {q : Bucket.Plan} {ts : Targets} {receiver : Nat} {hs : List Header} {rs : List Decoder}
    (a : Decoding raw deps code q ts receiver hs rs)
    {p : Program} (parsed : Translation raw deps p) {e : Endpoint} (member : e ∈ p.endpoints)
    (d : Snapshot) (hit : Region.sig d.input = tag e) :
    ∃ h ∈ hs, ∃ r ∈ rs, h.matchesSource p ts e = true ∧ r.link p h e = true ∧
      Reach code d ⟨5,[],[]⟩ (if h.accepts d = true ∧ r.extra d ∧
        decode e.types ((d.input.data.drop 4).map UInt8.toNat) =
          some (values d.input.data 4 e.types.length)
        then r.finish else GatedBucket.rejectPC q) := by
  obtain ⟨h,m,yes,path⟩ := a.admission.enter parsed member d hit
  have src := a.linked
  unfold decoders at src
  split at src
  · contradiction
  rename_i s eq
  cases Translation.unique parsed (show Translation raw deps s from ⟨by rw [eq]; rfl⟩)
  obtain ⟨name,_,width,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1
  have found := List.all_eq_true.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp src).2 h m) e member
  simp only [name,bne_self_eq_false,Bool.false_or] at found
  obtain ⟨r,mem,link⟩ := List.any_eq_true.mp found
  obtain ⟨_,types,start⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp link).1
  refine ⟨h,m,r,mem,yes,link,?_⟩
  apply Reach.step path
  by_cases allowed : h.accepts d = true
  · have size := (of_decide_eq_true (Bool.and_eq_true_iff.mp allowed).1).1
    rw [width] at size
    have long : 4 ≤ d.input.data.length := by omega
    have body := a.paths r mem d
    rw [start] at body
    simp only [allowed, ite_true, decode_iff long, size, true_and, and_true]
    simpa only [fits, types, and_comm] using body
  · simp only [allowed]
    exact Reach.done (by decide)

variable {raw : List Nat} {deps : Imports} {code : Bytes}
  {q : Bucket.Plan} {ts : Targets} {receiver : Nat} {hs : List Header} {rs : List Decoder}

/-- The source decoder rejects malformed arguments and unknown selectors alike.
    Both must take a verified byte path to the single rejection block. -/
theorem Decoding.invalid (a : Decoding raw deps code q ts receiver hs rs)
    {p : Program} (parsed : Translation raw deps p) (d : Snapshot)
    (invalid : route p d.input = (.invalid,[])) :
    Reach code d ⟨5,[],[]⟩ (GatedBucket.rejectPC q) := by
  have checked := a.admission.router.checked
  obtain ⟨s,hs,_,_,_,_,link⟩ := a.admission.router.elaborated
  cases Translation.unique parsed hs
  rcases (GatedService.invalid_iff checked link).mp invalid with
    ⟨nonempty,miss⟩ | ⟨m,selected,e,member,same,malformed⟩
  · refine ⟨_,_,?_,ReadPath.pure (GatedBucket.refused checked miss (.inl ?_))⟩
    · simp
    · simpa using nonempty
  · have hit := ((GatedBucket.selected checked).mp selected).2.trans same
    obtain ⟨_,_,_,_,_,_,path⟩ := a.enter parsed member d hit
    simpa only [malformed,reduceCtorEq,and_false,ite_false] using path

/-- Run a rejected read-only prefix including the entry lock and REVERT.
    Every cost includes the two PUSH0s and JUMPDEST at the common tail. -/
theorem Reach.reverted {f : World.Frame} {j : State} {bad : Nat}
    (path : Reach code (snapshot (start j f)) ⟨5,[],[]⟩ bad)
    (installed : Gate.Installed code bad)
    (bytes : j.ledger.code f.codeAt = code)
    (native : World.Calls.precompile f.codeAt = false) :
    ∃ gas, World.Execution.run j f =
      if f.gas < gas then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas - gas,[]⟩ := by
  subst code
  by_cases free : j.ledger.state.transient f.owner 0 = 0
  · obtain ⟨g,xs,room,steps⟩ := path
    have pre := Gate.Check.opened (p := start j f) installed.gate
      (by change (0:Nat) ≤ 1022; decide) free
    have done := steps.trans (ReadPath.pure (installed.deny.path _ xs [] room))
    have trace := pre.trans (done (Gate.opened (start j f)) rfl rfl rfl)
    refine ⟨115+(g+5),?_⟩
    rw [World.Execution.run,native]
    simp only [Bool.false_eq_true,↓reduceIte]
    split
    · exact trace.low (by assumption) j
    next enough =>
      refine Eq.trans (trace.paid (Nat.le_of_not_lt enough) j) ?_
      let last := next (Gate.opened (start j f)) (g+5) ⟨bad+3,0::0::xs,[]⟩ j
      have stop : EVM.step (image last) (World.Pure.input last.env) last.cpu = .halt 0 true [] := by
        change EVM.step (j.ledger.code f.codeAt) _ ⟨bad+3,0::0::xs,[]⟩ = _
        simp only [EVM.step,installed.deny.revert]
        rfl
      have final := halt (halt_pure (p := last) stop (Nat.zero_le _)) j
      simpa only [last,Gate.opened,Gate.moved,next,close,World.Exit.success,World.Execution.start,Nat.sub_zero,
        Nat.sub_sub,Bool.false_eq_true,↓reduceIte] using final
  · refine ⟨120,?_⟩
    rw [installed.run_locked native free,Gate.refusal]
    split <;> rfl

theorem Decoding.rejects (a : Decoding raw deps code q ts receiver hs rs)
    {p : Program} (parsed : Translation raw deps p) {j : State} {f : World.Frame}
    (bytes : j.ledger.code f.codeAt = code)
    (native : World.Calls.precompile f.codeAt = false)
    (invalid : route p (World.Pure.input f) = (.invalid,[])) :
    ∃ gas, World.Execution.run j f =
      if f.gas < gas then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas - gas,[]⟩ :=
  (a.invalid parsed (snapshot (start j f)) invalid).reverted
    (GatedBucket.installed a.admission.router.checked) bytes native

end Hence.IR.Auto.ServiceReplay
