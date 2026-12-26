import Hence.Core.Exec.Parts
import Hence.Core.Sound.Calls
import Hence.Core.Sound.Vacant
import Hence.Core.Sound.Prologue
import Hence.Core.Exec.Package
import Hence.Core.Spec.Host
import Hence.Core.Spec.Meaning

/-! A version that can be replaced, while it runs.

The checker proves the theorem about one call for the masked code. Here it
becomes one about the real code: the call ends in the same way, or it has
arrived where the upgrade is handed over. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage

variable {P : Package} {R V : Bytes} {n : Nat} {me : Address} {j : State} {f : Frame} {s : Spec.State}

/-- The places of the version test. -/
def headPlaces : List Nat := [0,22,23,24,26,27,29,30,31,33,34,35,36]

/-- The other places. What follows a hand-over is not among them. -/
def bodyPlaces (V : Bytes) : List Nat := [56,57,58,59] ++ places V V.length 114

/-- The number of the version stands at its place, whatever the version is. -/
def _root_.Hence.Core.Package.seats (P : Package) : Bool :=
  (P.places.lookup Spec.seat).any fun p => P.layout.entries[p.entry]? == some (.scalar [seatSlot]) &&
    P.among p.entry 0 == [(Spec.seat,{entry := p.entry})]

/-- Everything about the bytes and the layout of a version that can be replaced. `P` has the masked code. -/
structure Fronts (P : Package) (R : Bytes) (n : Nat) : Prop where
  real : Fronted R n
  masked : Fronted P.runtime n 36
  body : twins R P.runtime (bodyPlaces P.runtime) [59] = true
  whole : twins R P.runtime (headPlaces ++ bodyPlaces P.runtime) [36,59] = true
  wards : P.runtime[36]?.getD 0 = 0xfd ∧ P.runtime[59]?.getD 0 = 0
  place : P.seats = true
  rule : Spec.seatRule n ∈ P.spec.invariants
  lands : 116 ∈ bodyPlaces P.runtime
  free : P.guard = none
  filled : P.holes = []

/-- The conditions of `Fronts` as a computation. -/
def _root_.Hence.Core.Package.fronts (P : Package) (R : Bytes) (n : Nat) : Bool :=
  let V := P.runtime
  let ds := fun (bs : Bytes) => [56,114,116].all (EVM.jumpdests bs).contains
  R.take 118 == prologue n && V.take 36 == (prologue n).take 36 && decide (n < 256) && ds R && ds V &&
    twins R V (bodyPlaces V) [59] && twins R V (headPlaces ++ bodyPlaces V) [36,59] &&
    V[36]?.getD 0 == 0xfd && V[59]?.getD 0 == 0 &&
    P.seats &&
    P.spec.invariants.contains (Spec.seatRule n) && (bodyPlaces V).contains 116 && P.guard.isNone && P.holes.isEmpty

theorem fronts_sound (h : P.fronts R n = true) : Fronts P R n := by
  unfold Package.fronts at h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Option.isNone_iff_eq_none,List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩,p⟩,k⟩,l⟩,m⟩,n_⟩ := h
  have full : (prologue n).take 118 = prologue n := rfl
  exact ⟨⟨a.trans full.symm,c,d⟩,⟨b,c,e⟩,f,g,⟨h,i⟩,p,k,l,m,n_⟩

theorem account_install : account me (install me V j) = {account me j with code := V} := by
  unfold account install blockTime
  simp

theorem install_back (code : j.ledger.code me = R) : install me R (install me V j) = j := by
  unfold install
  have : (fun a => if a = me then R else if a = me then V else j.ledger.code a) = j.ledger.code := by
    funext a
    split
    · next e => rw [e,code]
    · rfl
  simp only [this]

variable [H : Hash] {asked : List Bytes} {p q : Process} {a : Outcome}

theorem Steps.code (a : Steps p q) : q.journal.ledger.code = p.journal.ledger.code := by
  induction a with
  | refl => rfl
  | next act _ ih => exact ih.trans (next_code act)

/-- What a frame was given, but for its gas. -/
def Given (p q : Process) : Prop := q.env = {p.env with gas := q.env.gas}

theorem next_kept (h : step p = .next q) : Given p q := by
  have moved {cost guard : Nat} {cpu : EVM.Frame} {k : State} {q : Process}
      (h : advance p cost guard cpu k = .next q) : Given p q := by
    unfold advance at h
    split at h
    · contradiction
    · cases h; rfl
  have copied {src : Bytes} {dst off size : Nat} {rest : List Nat} {mem : Bool} {q : Process}
      (h : copy p src dst off size rest mem = .next q) : Given p q := by
    unfold copy at h
    dsimp only at h
    split at h
    · contradiction
    · exact moved h
  unfold step at h
  split at h
  · exact moved h
  · split at h <;> contradiction
  · contradiction
  · unfold extra at h
    dsimp only at h
    split at h <;> first
      | contradiction
      | exact moved h
      | exact copied h
      | (split at h <;> first
          | contradiction
          | exact moved h
          | exact copied h
          | (cases h
             rename_i came
             replace came := begin_refused came
             unfold dial at came
             dsimp only at came
             split at came <;> try contradiction
             simp only [invoke] at came
             split at came <;> try contradiction
             split at came <;> try contradiction
             split at came <;> try contradiction
             cases came
             rfl)
          | (cases h
             rename_i t a came
             have it := answered came
             have env := (dialled_shape it.dials).1
             have same : (finishCall t a).env = {t.suspended.env with gas := (finishCall t a).env.gas} := rfl
             exact same.trans (by rw [env])))

theorem Steps.given (a : Steps p q) : Given p q := by
  induction a with
  | refl => rfl
  | next act _ ih =>
    have one := next_kept act
    unfold Given at *
    rw [ih,one]

theorem Steps.seen (a : Steps p q) : q.observations = p.observations := by
  induction a with
  | refl => rfl
  | next act _ ih => exact ih.trans (historyNext act)

/-- An instruction does not change the number of open calls. -/
theorem next_depth (h : step p = .next q) : q.journal.depth = p.journal.depth := by
  have moved {cost guard : Nat} {cpu : EVM.Frame} {k : State} {q : Process}
      (h : advance p cost guard cpu k = .next q) (same : k.depth = p.journal.depth) : q.journal.depth = p.journal.depth := by
    unfold advance at h
    split at h
    · contradiction
    · cases h; exact same
  have copied {src : Bytes} {dst off size : Nat} {rest : List Nat} {mem : Bool} {q : Process}
      (h : copy p src dst off size rest mem = .next q) : q.journal.depth = p.journal.depth := by
    unfold copy at h
    dsimp only at h
    split at h
    · contradiction
    · exact moved h rfl
  unfold step at h
  split at h
  · exact moved h rfl
  · split at h <;> contradiction
  · contradiction
  · unfold extra at h
    dsimp only at h
    split at h <;> first
      | contradiction
      | exact moved h rfl
      | exact copied h
      | (split at h <;> first
          | contradiction
          | exact moved h rfl
          | exact copied h
          | (cases h
             rename_i came
             replace came := begin_refused came
             unfold dial at came
             dsimp only at came
             split at came <;> try contradiction
             simp only [invoke] at came
             split at came <;> try contradiction
             split at came <;> try contradiction
             split at came <;> try contradiction
             cases came
             rfl)
          | (cases h
             rename_i came
             have it := answered came
             rw [it.journal]; rfl))

theorem Steps.depth (a : Steps p q) : q.journal.depth = p.journal.depth := by
  induction a with
  | refl => rfl
  | next act _ ih => exact ih.trans (next_depth act)

/-- A process of a frame that has called nobody is given by its gas, its place, its world and the last answer
    of the machine itself. -/
theorem Steps.form (a : Steps (start j f) q) :
    q = put {start j f with returnData := q.returnData} q.env.gas q.cpu q.journal := by
  have env := a.given
  have seen := a.seen
  obtain ⟨e,c,k,d,o⟩ := q
  subst seen
  exact congrArg (fun e => (⟨e,c,k,d,[]⟩ : Process)) env

theorem Steps.watched {Q : Inspection} (a : Steps p q) {b : Outcome} (w : Watched Q j q b) : Watched Q j p b := by
  induction a with
  | refl => exact w
  | next act _ ih => exact .next act (ih w)

/-- A frame that comes to its end without calls. -/
theorem Steps.run {e : Exit} {left : Nat} (native : precompile f.codeAt = false) (a : Steps (start j f) q)
    (stop : step q = .halt e left) : Execution.run j f = some (close j q e left) := by
  unfold Execution.run
  rw [ite_eq_right (by simp [native])]
  exact (a.eval j).trans (halt stop j)

/-- The word at the seat is what the specification says. -/
theorem seats_word (h : P.seats = true) {phys left : Nat → Nat} (rep : Storage.Represents P.layout asked phys (P.cells s) left) :
    phys seatSlot = s Spec.seat [] := by
  simp only [Package.seats,Option.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨k,_⟩,_,entry,place⟩ := h
  have valid : P.layout.Valid ⟨k,[],0⟩ := ⟨_,entry,by exact ⟨rfl,Nat.zero_lt_one⟩⟩
  have free : P.layout.Asked asked ⟨k,[],0⟩ := by
    intro b e
    unfold Storage.Layout.preimages at e
    rw [entry] at e
    contradiction
  have := rep.read valid free
  rw [← hold_spread,P.hold_alone (c := ⟨k,[],0⟩) place rfl] at this
  unfold Storage.Layout.slot at this
  rw [entry] at this
  exact this

theorem Fronts.word (F : Fronts P R n) {x : Account} (at_ : P.At asked x (.idle s)) :
    x.storage seatSlot = s Spec.seat [] := seats_word F.place at_.phase.2.1

omit H in
private theorem between (t : String) (lo hi : Nat) :
    ((Spec.Expr.op .eq (.read t []) (.lit 0)).or ((Spec.Expr.op .le (.lit lo) (.read t [])).and
      (.op .lt (.read t []) (.lit hi)))).True s Spec.nobody [] ↔ s t [] = 0 ∨ lo ≤ s t [] ∧ s t [] < hi := by
  unfold Spec.Expr.True
  simp only [Spec.Expr.or,Spec.Expr.and,Spec.Expr.eval,Spec.evalAll,Spec.Op.apply,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def]
  generalize s t [] = v
  by_cases a : v = 0 <;> by_cases b : lo ≤ v <;> by_cases c : v < hi <;> simp [a,b,c]

omit H in
theorem seat_holds : (Spec.seatRule n).rule.Holds s ↔
    s Spec.seat [] = 0 ∨ n * 2^160 ≤ s Spec.seat [] ∧ s Spec.seat [] < (n+1) * 2^160 := between _ _ _

omit H in
theorem seat_low {v : Nat} (h : v = 0 ∨ n * 2^160 ≤ v ∧ v < (n+1) * 2^160) : ¬ n < v >>> 160 := by
  rw [Nat.shiftRight_eq_div_pow,Nat.not_lt]
  rcases h with rfl | ⟨_,h⟩
  · rw [Nat.zero_div]; exact Nat.zero_le _
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 160)).mpr h)

/-- No later version runs, as far as version `n` knows. -/
theorem Fronts.runs (F : Fronts P R n) {x : Account} (at_ : P.At asked x (.idle s)) :
    ¬ n < x.storage seatSlot >>> 160 := by
  have rule := seat_holds.mp (at_.phase.2.2.2 _ F.rule)
  rw [F.word at_]
  exact seat_low rule

/-- STOP ends a frame without an answer. -/
theorem stop_here (h : (image p)[p.cpu.pc]?.getD 0 = 0) : step p = .halt (.returned []) p.env.gas := by
  unfold step EVM.Storage.step EVM.step
  dsimp only
  rw [h]
  exact ite_eq_right (Nat.not_lt_zero _)

/-- One call of the account, while version `n` runs. -/
theorem Fronts.call (F : Fronts P R n) (cert : P.Runtime) (own : Own me f) (native : precompile me = false)
    (sane : Sane j f) (funds : f.value ≤ j.ledger.balance me) (code : j.ledger.code me = R) (tick : P.Ticks (blockTime j))
    (at_ : P.At asked (account me (install me P.runtime j)) (.idle s))
    (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H P.layout.risk asked) :
    ∃ o t, P.Meets asked (install me P.runtime j) f s o t ∧ P.Ready asked me o.pending t ∧
      ((∃ q e left, Steps (start j f) q ∧ step q = .halt e left ∧
          o = {close j q e left with pending := install me P.runtime (close j q e left).pending} ∧
          (e.success = true → q.cpu.pc ≠ 59 ∧ Steps (start (install me P.runtime j) f) (host me P.runtime q) ∧
            step (host me P.runtime q) = .halt e left)) ∨
        ∃ q, Steps (start j f) q ∧ q.cpu.pc = 59 ∧
          Steps (start (install me P.runtime j) f) (host me P.runtime q) ∧
          step (host me P.runtime q) = .halt (.returned []) q.env.gas ∧
          o = close (install me P.runtime j) (host me P.runtime q) (.returned []) q.env.gas) := by
  obtain ⟨owner,here⟩ := own
  subst here
  have ready : P.Ready asked f.codeAt (install f.codeAt P.runtime j) s :=
    ⟨at_.code,at_.fixed _ rfl,at_.phase.2.1,at_.phase.2.2,at_.keyed _ rfl,at_.words,at_.brief,at_.quiet,tick⟩
  have entry : Seen P.runtime (headPlaces ++ bodyPlaces P.runtime) (start j f).cpu.pc :=
    .inl (List.mem_append_left _ List.mem_cons_self)
  obtain ⟨o,t,ran,meets,after⟩ := cert.call ready ⟨owner,rfl,native,sane.small,sane.value,sane.data⟩ funds sane.ether
    (twin_hashed F.whole (fun i m => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl
      · exact .inr F.wards.1
      · exact .inl F.wards.2) (p := start j f) code entry j _ |> fun h b m => known b (h b m)) safe
  refine ⟨o,t,meets,after,?_⟩
  have word : (account f.codeAt (install f.codeAt P.runtime j)).storage seatSlot = seatOf j f.owner := by rw [owner]; rfl
  have old := F.runs at_
  rw [word] at old
  have hr := head_goes (p := start j f) (g := f.gas) (j := j) F.real.head code
  have there : (install f.codeAt P.runtime j).ledger.code f.codeAt = P.runtime := ite_eq_left rfl
  have hm := head_goes (p := start (install f.codeAt P.runtime j) f) (g := f.gas) (j := install f.codeAt P.runtime j)
    F.masked there
  rw [show (start j f).env.owner = f.owner from rfl,ite_eq_right old] at hr
  rw [show (start (install f.codeAt P.runtime j) f).env.owner = f.owner from rfl,
    show seatOf (install f.codeAt P.runtime j) f.owner = seatOf j f.owner from rfl,ite_eq_right old,
    show (install f.codeAt P.runtime j).warmSlot = j.warmSlot from rfl] at hm
  generalize headPrice (j.warmSlot f.owner seatSlot) (n < seatOf j f.owner >>> 160) = c at hr hm
  have only {q : Process} {e : Exit} {left : Nat} (a : Steps (start (install f.codeAt P.runtime j) f) q)
      (stop : step q = .halt e left) : o = close (install f.codeAt P.runtime j) q e left :=
    Option.some.inj (ran.symm.trans (a.run native stop))
  by_cases enough : c ≤ f.gas
  · have toBody := hr.on enough
    have toBody' := hm.on enough
    have at116 : 116 ∈ bodyPlaces P.runtime := F.lands
    obtain ⟨q,a,b,done⟩ := twin_walk (me := f.codeAt) F.body
      (p := put (start j f) (f.gas-c) ⟨116,[seatOf j f.owner],[]⟩ (glance j f.owner seatSlot)) code (.inl at116)
    have whole := toBody.trans a
    have whole' : Steps (start (install f.codeAt P.runtime j) f) (host f.codeAt P.runtime q) := toBody'.trans b
    rcases done with ⟨stop,_⟩ | ⟨e,left,out,stop,stop'⟩ | ⟨_,stop'⟩
    · have pc := List.mem_singleton.mp stop
      have stop' : step (host f.codeAt P.runtime q) = .halt (.returned []) q.env.gas := stop_here (by
        rw [host_image]
        change P.runtime[q.cpu.pc]?.getD 0 = 0
        rw [pc]; exact F.wards.2)
      exact .inr ⟨q,whole,pc,whole',stop',only whole' stop'⟩
    · exact .inl ⟨q,e,left,whole,stop,(only whole' stop').trans host_close,fun _ => ⟨fun pc => out (by
        rw [pc]; exact ⟨List.mem_cons_self,by simp [bodyPlaces]⟩),whole',stop'⟩⟩
    · have none_ := whole'.eval (install f.codeAt P.runtime j)
      rw [run_eval ran,eval,drive,stop'] at none_
      contradiction
  · obtain ⟨r,a,stop⟩ := hr.out (Nat.lt_of_not_le enough)
    obtain ⟨r',a',stop'⟩ := hm.out (Nat.lt_of_not_le enough)
    refine .inl ⟨r,_,_,a,stop,(only a' stop').trans ?_,nofun⟩
    unfold close
    rw [a.seen,a'.seen]
    rfl

end Hence.Core.Sound
