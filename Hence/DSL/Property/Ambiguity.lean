import Hence.DSL.Semantics
import Hence.DSL.Source

namespace Hence.DSL.Diagnostic

/-! Check a proposed counterexample to determinacy directly against the source.
    The search is separate. A failed probe has no logical significance. -/

/-- A partial assignment for implicit fields. The equation supplies all known values. -/
abbrev Guess := List (String × Nat)

def caller : Nat := 65536

def guess (vs : Guess) : State
  | .scalar f => (vs.lookup f).getD 0
  | _ => 0

def propose (p : Plan) (s : State) (v : Guess) : State := fun k =>
  ((equation k p.updates).known (s k)).getD (guess v k)

def fits (e : Equation) (x y : Nat) : Bool :=
  match e.bases with
  | [none] => decide (e.plus ≤ y) && e.constraints.all fun c =>
      c.2.eval {args := y :: c.1} == some 1
  | _ => e.known x == some y

def valid (d : Contract) (s : State) : Bool :=
  d.addresses.all (fun f => Ty.address.fits (s (.scalar f))) &&
  d.invariants.all fun
    | .holds e => e.eval {read := s} == some 1
    | _ => false

def accepts (d : Contract) (p : Plan) (s : State) (v : Guess) : Bool :=
  let t := propose p s v
  valid d t && p.updates.all fun u =>
    fits (equation u.target p.updates) (s u.target) (t u.target)

def different (d : Contract) (name : String) (args : List Nat) (field : String) (x y : Guess) : Bool :=
  match d.initializer.execute {sender := caller}, d.method name with
  | some init, some m =>
    let s := propose init empty []
    match m.execute {sender := caller, read := s, args} with
    | some p =>
      let k := Key.scalar field
      match init.result, p.result with
      | .success _, .success _ =>
        d.valid && accepts d init empty [] && guess x k != guess y k &&
        propose p s x k == guess x k && propose p s y k == guess y k &&
        accepts d p s x && accepts d p s y
      | _,_ => false
    | _ => false
  | _,_ => false

def probe (raw : List Nat) (name : String) (args : List Nat) (field : String) (x y : Guess) : Bool :=
  match Source.parse raw with
  | .ok pr => different pr.contract name args field x y
  | _ => false

theorem exactFit {e : Equation} {x y : Nat} (h : fits e x y = true) : e.holds x y := by
  rcases e with ⟨bs,plus,minus,cs⟩
  cases bs with
  | nil => exact (Equation.known_iff (by simp)).mp (by simpa [fits] using h)
  | cons b bs =>
    cases bs with
    | cons b' bs =>
      cases b <;> cases cs <;> simp [fits, Equation.known] at h
    | nil =>
      cases b with
      | some a => exact (Equation.known_iff (by simp)).mp (by simpa [fits] using h)
      | none =>
        simp [fits,-Prod.forall] at h
        have positive : ∃ v, minus ≤ v ∧ y + minus = v + plus :=
          ⟨y + minus - plus, by omega, by omega⟩
        cases cs with
        | nil => exact positive
        | cons x xs => exact ⟨positive, h.2⟩

theorem validState {d : Contract} {s} (ok : valid d s = true) : d.invariant s := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at ok
  refine ⟨ok.1, fun i mem => ?_⟩
  have test := ok.2 i mem
  cases i <;> simp_all [Invariant.holdsAt]

theorem realizes {d : Contract} {p : Plan} {s : State} {v : Guess} {n : Nat}
    (pass : p.result = .success n) (ok : accepts d p s v = true) :
    p.realizes d s (propose p s v) := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true] at ok
  rw [Plan.realizes,pass]
  refine ⟨fun k => ?_, validState ok.1⟩
  by_cases written : ∃ u ∈ p.updates, u.target = k
  · obtain ⟨u,mem,rfl⟩ := written
    exact exactFit (ok.2 u mem)
  · have absent : ∀ u ∈ p.updates, u.target ≠ k := fun u a b => written ⟨u,a,b⟩
    simp [propose,equation_untouched absent,Equation.known,Equation.holds]

def Ambiguous (raw : List Nat) (name : String) (args : List Nat) (field : String) (x y : Nat) : Prop :=
  ∃ pr : Source.Program, Source.Translation raw pr ∧
  ∃ o s, ∃ out : Outcome, ∃ a b, pr.contract.initializes caller [] o s ∧
    (∃ n, o.result = .success n) ∧ (∃ n, out.result = .success n) ∧
    pr.contract.admits name {sender := caller, args, read := s} [] out a ∧
    pr.contract.admits name {sender := caller, args, read := s} [] out b ∧
    a (.scalar field) = x ∧ b (.scalar field) = y ∧ x ≠ y

theorem sound {raw name args field x y} (ok : probe raw name args field x y = true) :
    Ambiguous raw name args field (guess x (.scalar field)) (guess y (.scalar field)) := by
  unfold probe at ok
  split at ok
  case _ pr hp =>
    refine ⟨pr, ⟨by rw [hp]; rfl⟩, ?_⟩
    unfold different at ok
    split at ok
    case _ init m create meth =>
      dsimp only at ok
      split at ok
      case _ p call =>
        split at ok
        case _ a b initOk pass =>
          simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
          obtain ⟨⟨⟨⟨⟨⟨valid, boot⟩, ne⟩, fx⟩, fy⟩, left⟩, right⟩ := ok
          have start := realizes initOk boot
          have inv : pr.contract.invariant (propose init empty []) := by
            rw [Plan.realizes,initOk] at start
            exact start.2
          have booted : pr.contract.initializes caller [] init.toOutcome (propose init empty []) :=
            ⟨valid, rfl, init, create, rfl, start⟩
          refine ⟨_, _, p.toOutcome, _, _, booted, ⟨_, initOk⟩, ⟨_, pass⟩, ?_, ?_, fx, fy, ne⟩
          · refine ⟨valid, rfl, inv, ?_⟩
            rw [meth]
            exact ⟨p, call, rfl, realizes pass left⟩
          · refine ⟨valid, rfl, inv, ?_⟩
            rw [meth]
            exact ⟨p, call, rfl, realizes pass right⟩
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- Check the facts used for arithmetic refutation independently of the search.
    Only known, unconstrained equations can fix coordinates in this reduction. -/
def forcedAt (d : Contract) (name : String) (args : List Nat)
    (invs : List Invariant) (fixed : Guess) : Bool :=
  match d.initializer.execute {sender := caller}, d.method name with
  | some init, some m =>
    let s := propose init empty []
    match m.execute {sender := caller, read := s, args} with
    | some p =>
      match init.result, p.result with
      | .success _, .success _ =>
        d.valid && accepts d init empty [] && invs == d.invariants &&
        fixed.all fun pair =>
          let k := Key.scalar pair.1
          let e := equation k p.updates
          decide (none ∉ e.bases) && e.known (s k) == some pair.2
      | _,_ => false
    | _ => false
  | _,_ => false

def obligations (raw : List Nat) (name : String) (args : List Nat)
    (invs : List Invariant) (fixed : Guess) : Bool :=
  match Source.parse raw with
  | .ok pr => forcedAt pr.contract name args invs fixed
  | _ => false

def Impossible (raw : List Nat) (name : String) (args : List Nat) : Prop :=
  ∃ pr : Source.Program, Source.Translation raw pr ∧
    ∃ o s, pr.contract.initializes caller [] o s ∧ (∃ n, o.result = .success n) ∧
      ∀ out t, ¬ pr.contract.admits name {sender := caller, args, read := s} [] out t

def Conflict (invs : List Invariant) (fixed : Guess) : Prop :=
  ∀ t : State, (∀ p ∈ fixed, t (.scalar p.1) = p.2) →
    (∀ i ∈ invs, i.holdsAt t) → False

theorem refute {raw name args invs fixed}
    (ok : obligations raw name args invs fixed = true)
    (clash : Conflict invs fixed) : Impossible raw name args := by
  unfold obligations at ok
  split at ok
  case _ pr hp =>
    refine ⟨pr, ⟨by rw [hp]; rfl⟩, ?_⟩
    unfold forcedAt at ok
    split at ok
    case _ init m create meth =>
      dsimp only at ok
      split at ok
      case _ p call =>
        split at ok
        case _ a b initOk pass =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
            decide_eq_true_eq] at ok
          obtain ⟨⟨⟨valid, boot⟩, rfl⟩, facts⟩ := ok
          have booted : pr.contract.initializes caller [] init.toOutcome (propose init empty []) :=
            ⟨valid, rfl, init, create, rfl, realizes initOk boot⟩
          refine ⟨_, _, booted, ⟨_, initOk⟩, ?_⟩
          intro out t admission
          have run := admission.2.2.2
          rw [meth] at run
          obtain ⟨q,hq,_,real⟩ := run
          have eq : q = p := Option.some.inj (hq.symm.trans call)
          subst q
          rw [Plan.realizes,pass] at real
          refine clash t (fun x mem => ?_) real.2.2
          obtain ⟨noHole,val⟩ := facts x mem
          exact Option.some.inj (((Equation.known_iff noHole).mpr (real.1 _)).symm.trans val)
        · contradiction
      · contradiction
    · contradiction
  · contradiction

end Hence.DSL.Diagnostic
