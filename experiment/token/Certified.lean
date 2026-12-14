import token.Deploy
import token.Binding

namespace Fixed.Certificate
open Protocol FixedToken

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {e : Env} {b c : Book} {q : Request} {u : List Nat}

theorem changes_iff (nd : u.Nodup) (cov : Covers u e.caller q)
    (en : Enabled e b q) (massEq : mass u c = mass u b) :
    Equations (meaning e b q).changes (read b) (read c) ↔ Action e b c q := by
  cases q <;> try exact unchanged
  case invalid => exact False.elim en
  case approve s n =>
    obtain ⟨st, ho, hs⟩ := en
    rw [Action, and_iff_right st]
    exact approve_equations ho hs
  case transfer d n =>
    obtain ⟨st, hs, hd, _⟩ := en
    obtain ⟨cs,cd⟩ := cov
    change Equations (movementRules e.caller d n) (read b) (read c) ↔ _
    rw [Action, and_iff_right st, move_equations, solve nd cs cd massEq, flow_iff hs hd, same_iff, and_comm]
  case transferFrom s d n =>
    obtain ⟨st, hs, hd, _, ht, _⟩ := en
    obtain ⟨cs,cd,_⟩ := cov
    have rules : (meaning e b (.transferFrom s d n)).changes =
        if allow b s e.caller = ERC20.unlimited then movementRules s d n
        else .debit (.limit ⟨s⟩ ⟨e.caller⟩) n :: movementRules s d n := by
      by_cases inf : allow b s e.caller = FixedToken.unlimited <;>
        simp [meaning, transferFrom, context, read, answer, Rules.combine, inf, show ERC20.unlimited = FixedToken.unlimited from rfl] <;> rfl
    rw [rules, Action, and_iff_right st, ERC20.transferFrom]
    by_cases inf : allow b s e.caller = ERC20.unlimited
    · rw [ite_eq_left inf, move_equations, solve nd cs cd massEq, flow_iff hs hd, same_iff,
        ite_eq_left (show allowances b ⟨s⟩ ⟨e.caller⟩ = ERC20.unlimited from inf)]
    · rw [ite_eq_right inf, spend_equations, solve nd cs cd massEq, flow_iff hs hd, spend_iff hs ht,
        ite_eq_right (show allowances b ⟨s⟩ ⟨e.caller⟩ ≠ ERC20.unlimited from inf)]
      rfl

def accepts (u : List Nat) (e : Env) (b c : Book) :=
  (dispatch e b).admits (invariantHolds u) (read b) (read c)

theorem equivalent (nd : u.Nodup) (w : Well u b) (cov : Covers u e.caller (decode e.input))
    (fit : Fits (decode e.input)) :
    accepts u e b c ↔ Action e b c (decode e.input) := by
  unfold accepts
  rw [dispatch_eq, Answer.admits, no_fault, invariant_eq]
  constructor
  · rintro ⟨en,inv,eq⟩
    exact (changes_iff nd cov en (inv.trans w.total.symm)).mp eq
  · intro act
    have en := action_enabled w act
    have inv := (preserved nd w cov fit act).total
    exact ⟨en,inv,(changes_iff nd cov en (inv.trans w.total.symm)).mpr act⟩

theorem determined (nd : u.Nodup) (w : Well u b) (cov : Covers u e.caller (decode e.input))
    (fit : Fits (decode e.input)) :
    (dispatch e b).fault = none ↔ ∃! post, accepts u e b post := by
  rw [dispatch_eq,no_fault,← successful]
  constructor
  · intro h
    refine ⟨(result e b).next b, (equivalent nd w cov fit).mpr ((action_iff w).mp ⟨h,rfl⟩),?_⟩
    intro c act
    exact ((action_iff w).mpr ((equivalent nd w cov fit).mp act)).2.symm
  · rintro ⟨c,act,_⟩
    exact ((action_iff w).mpr ((equivalent nd w cov fit).mp act)).1

#print axioms equivalent
#print axioms determined

def observe : Out → Option Reply
  | .ok data logs _ => some (.ok data logs [])
  | .revert data => some (.revert data)
  | .forbidden => some .forbidden
  | .invalid => none

def start (sender value : Nat) : Answer Key :=
  if value = 0 then FixedToken.creation sender else invalid

theorem creation_bytes (self sender value : Nat) :
    observe (Strict.create keccak self sender value) = some (report self (start sender value)) := by
  rw [Strict.constructor]
  by_cases hv : value = 0 <;> by_cases hz : sender = 0 <;>
    simp [hv,hz,start,FixedToken.creation,initialContext,Protocol.guard,zero,Rules.combine,Protocol.change,Protocol.emit] <;> rfl

theorem creation_state {sender : Nat} (nd : u.Nodup) (hs : sender ∈ u) (nz : sender ≠ 0) :
    FixedToken.initializes sender u (read c) ↔ c = minted sender := by
  change (start sender 0).admits (invariantHolds u) zeroState (read c) ↔ _
  have fault : (start sender 0).fault = none := by
    simp [start,FixedToken.creation,initialContext,Protocol.guard,zero,nz,Rules.combine,Protocol.change,Protocol.emit]
  have eq : Equations (start sender 0).changes (read (fun _ => 0)) (read c) ↔ c = minted sender := by
    change Equations [.assign (Key.balance ⟨sender⟩) FixedToken.supply] _ _ ↔ _
    rw [components,funext_iff]
    have point (i : Nat) :
        (equation (Key.balance ⟨i⟩) [.assign (Key.balance ⟨sender⟩) FixedToken.supply]).holds
            (bal (fun _ => 0) i) (bal c i) ↔ c (.balance i) = minted sender (.balance i) := by
      by_cases h : i = sender <;> simp [equation,Equation.holds,bal,minted,put,h]; rfl
    simp only [point]
    simp [equation,Equation.holds,allow]
    constructor
    · rintro ⟨hb,ha⟩ (i|⟨i,j⟩)
      · exact hb i
      · exact (ha i j).trans (by simp [minted,put])
    · exact fun h => ⟨fun i => h (.balance i),fun i j => (h (.allowance i j)).trans (by simp [minted,put])⟩
  have z : zeroState = read (fun _ => 0) := by funext i; cases i <;> rfl
  rw [z]
  rw [Answer.admits, and_iff_right fault, eq, invariant_eq]
  exact ⟨And.right, by rintro rfl; exact ⟨(init_well nd hs nz).total,rfl⟩⟩

-- State transitions are quantified over all candidate books. The only
-- executable function used to select a DSL body is the generated table.
structure Matches (u : List Nat) (e : Env) (st : Store) (b : Book) : Prop where
  machine : Verified u e st b
  bytes : observe (run e st) = some (report e.self (dispatch e b))
  exact : ∀ c, accepts u e b c ↔ (run e st).success ∧ State e.hash u ((run e st).after st) c
  unique : (dispatch e b).fault = none ↔ ∃! c, accepts u e b c

def History (self : Nat) (u : List Nat) : Store → Book → List Frame → Prop
  | st,b,[] => State keccak u st b
  | st,b,f::fs =>
    let env := f.env keccak self
    Matches u env st b ∧ History self u ((run env st).after st) ((result env b).next b) fs

theorem history {st : Store} (nd : u.Nodup) (sep : Separated keccak u)
    (a : State keccak u st b) (self : Nat) (fs : List Frame) (cov : ∀ f ∈ fs, f.covered u) :
    History self u st b fs := by
  induction fs generalizing st b with
  | nil => exact a
  | cons f fs ih =>
    let e := f.env keccak self
    have cover : Covers u e.caller (decode e.input) := cov f (by simp)
    have fit : Fits (decode e.input) := decode_fits _ _
    have v : Verified u e st b := single nd sep a self f cover
    refine ⟨⟨v, ?_, fun _ => (equivalent nd a.valid cover fit).trans (v.exact_action _),
      determined nd a.valid cover fit⟩, ih v.next_state (fun _ hf => cov _ (by simp [hf]))⟩
    change observe (run e st) = some (report e.self (dispatch e b))
    rw [v.exact_bytes,dispatch_eq,observations,result]
    cases spec e b (decode e.input) <;> rfl

theorem complete (self sender value : Nat) (fs : List Frame) :
    Protocol.complete ABI.Token.functions endpoints = true ∧ ABI.Token.creationABI = ["nonpayable"] ∧
    Strict.image.length = 1107 ∧ runtime.length = 999 ∧
    observe (Strict.create keccak self sender value) = some (report self (start sender value)) ∧
    (value = 0 → sender ≠ 0 →
      (∀ c, FixedToken.initializes sender (scope sender fs) (read c) ↔
        c = minted sender) ∧
      Strict.create keccak self sender value =
        .ok runtime (event self transferTopic 0 sender ERC20.supply) (initial keccak sender) ∧
      (layoutOK keccak (scope sender fs) = true →
        History self (scope sender fs) (initial keccak sender) (minted sender) fs)) := by
  have size := Strict.complete self sender value fs
  refine ⟨completeABI,constructorABI,size.1,size.2.1,creation_bytes ..,?_⟩
  rintro rfl nz
  have nd : (scope sender fs).Nodup := distinct_nd _
  have hs : sender ∈ scope sender fs := (mem_distinct ..).mpr (by simp)
  refine ⟨fun _ => creation_state nd hs nz,by rw [Strict.constructor]; simp [nz],fun ok => ?_⟩
  have sep := separated ok
  exact history nd sep (constructor_ok nd sep hs nz self 0).2 self fs (fun _ hf => scope_covers sender hf)

#print axioms complete
end Fixed.Certificate
