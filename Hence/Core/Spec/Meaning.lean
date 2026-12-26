import Hence.Core.Spec.Flow

/-!
The meaning of a specification. All expressions read the state at entry.
Updates form one simultaneous change that is committed at the end, or at a
call that lets other contracts in.
-/
namespace Hence.Core.Spec

/-- Arithmetic is exact and unbounded. A negative difference and a division by
    zero have no value. Zero to the power zero is one. -/
def Op.apply : Op → Nat → Nat → Option Nat
  | .add, x, y => some (x + y)
  | .sub, x, y => if y ≤ x then some (x - y) else none
  | .mul, x, y => some (x * y)
  | .div, x, y => if y = 0 then none else some (x / y)
  | .mod, x, y => if y = 0 then none else some (x % y)
  | .pow, x, y => some (x ^ y)
  | .eq, x, y => some (if x = y then 1 else 0)
  | .lt, x, y => some (if x < y then 1 else 0)
  | .le, x, y => some (if x ≤ y then 1 else 0)

mutual
def Expr.eval (s : State) (c : Ctx) (env : List Nat) : Expr → Option Nat
  | .lit n => some n
  | .var i => env[i]?
  | .ctx a => some (c.get a)
  | .read t keys => do return s t (← evalAll s c env keys)
  | .op o x y => do o.apply (← x.eval s c env) (← y.eval s c env)
  | .ite p x y => do if (← p.eval s c env) = 0 then y.eval s c env else x.eval s c env
def evalAll (s : State) (c : Ctx) (env : List Nat) : List Expr → Option (List Nat)
  | [] => some []
  | e :: es => do return (← e.eval s c env) :: (← evalAll s c env es)
end

/-- An undefined condition is not true. -/
def Expr.True (s : State) (c : Ctx) (env : List Nat) (e : Expr) : Prop :=
  e.eval s c env = some 1

instance (s c env) (e : Expr) : Decidable (e.True s c env) := inferInstanceAs (Decidable (_ = _))

/-- At most one number is picked. -/
def Choice.Picks : Choice → (Nat → Prop) → Nat → Prop
  | .only, p, n => p n ∧ ∀ m, p m → m = n
  | .least, p, n => p n ∧ ∀ m, p m → n ≤ m
  | .greatest, p, n => p n ∧ ∀ m, p m → m ≤ n

theorem Choice.Picks.unique {k : Choice} {p : Nat → Prop} {a b : Nat}
    (ha : k.Picks p a) (hb : k.Picks p b) : a = b := by
  cases k <;> (have ab := ha.2 b hb.1; have ba := hb.2 a ha.1; omega)

/- ## Updates -/

inductive Delta where
  | set (value : Nat)
  | add (value : Nat)
  | sub (value : Nat)
  | solve (choice : Choice)
  deriving Repr, DecidableEq

structure Update where
  table : String
  keys : List Nat
  delta : Delta
  deriving Repr, DecidableEq

/-- Keys are already evaluated, so two names of one account meet here. -/
def deltas (us : List Update) (t : String) (keys : List Nat) : List Delta :=
  (us.filter fun u => u.table == t && u.keys == keys).map (·.delta)

def credits (ds : List Delta) : Nat := (ds.map fun | .add n => n | _ => 0).sum
def debits (ds : List Delta) : Nat := (ds.map fun | .sub n => n | _ => 0).sum
def assigned (ds : List Delta) : List Nat := ds.filterMap fun | .set n => some n | _ => none
def solved (ds : List Delta) : Bool := ds.any fun | .solve _ => true | _ => false

/-- An assignment cannot be combined with any other update of the same place. -/
def clash (ds : List Delta) : Bool := !(assigned ds).isEmpty && ds.length != 1

/-- A debit is covered by the value at entry, not by a credit of the same transition. -/
def funded (ds : List Delta) (start : Nat) : Bool := debits ds ≤ start

/-- The final value where no unknown is involved. -/
def result (ds : List Delta) (start : Nat) : Nat :=
  match assigned ds with
  | v :: _ => v
  | [] => start - debits ds + credits ds

def State.update (s : State) (us : List Update) : State :=
  fun t keys => result (deltas us t keys) (s t keys)

/-- Every place changes as written. An unknown receives at least its credits. -/
def Changes (us : List Update) (s t : State) : Prop :=
  ∀ table keys, let ds := deltas us table keys
    if solved ds then credits ds ≤ t table keys else t table keys = result ds (s table keys)

/- ## Invariants -/

/-- Invariants never depend on the caller. -/
def nobody : Ctx := {sender := 0, self := 0}

def keysFit : List Ty → List Nat → Prop
  | [], [] => True
  | t :: ts, n :: ns => t.has n = true ∧ keysFit ts ns
  | _, _ => False

/-- `n` is the sum of `f` over all objects of these types. `owners` lists those whose value is not zero, each once.
Keys that do not fit the types belong to no object and do not count. -/
def Adds (types : List Ty) (f : List Nat → Nat) (n : Nat) : Prop :=
  ∃ owners : List (List Nat), owners.Nodup ∧ (∀ k, k ∈ owners ↔ keysFit types k ∧ f k ≠ 0) ∧ (owners.map f).sum = n

def Rule.Holds (s : State) : Rule → Prop
  | .holds p => p.True s nobody []
  | .every tys p => ∀ keys, keysFit tys keys → p.True s nobody keys
  | .sum outer types part total => ∀ keys, keysFit outer keys → ∃ f n, total.eval s nobody keys = some n ∧
      (∀ k, keysFit types k → part.eval s nobody (keys ++ k) = some (f k)) ∧ Adds types f n
  | .grows .. => True

/-- Rules that compare the states before and after a transition. -/
def Rule.Keeps (s t : State) : Rule → Prop
  | .grows num den => ∃ n d n' d', num.eval s nobody [] = some n ∧ den.eval s nobody [] = some d ∧
      num.eval t nobody [] = some n' ∧ den.eval t nobody [] = some d' ∧ n * d' ≤ n' * d
  | _ => True

/-- Every declared table holds values of its type. -/
def Typed (tables : List Table) (s : State) : Prop :=
  ∀ t ∈ tables, ∀ keys, t.value.has (s t.name keys) = true

def Valid (p : Spec) (s : State) : Prop :=
  Typed p.tables s ∧ ∀ i ∈ p.invariants, i.rule.Holds s

/-- `ether` is enough for this. Without a value it is not. -/
def Due.Covered (s : State) (ether : Nat) : Due → Prop
  | .value e => ∃ n, e.eval s nobody [] = some n ∧ n ≤ ether
  | .sum types part => ∃ f n, (∀ k, keysFit types k → part.eval s nobody k = some (f k)) ∧ Adds types f n ∧ n ≤ ether

theorem Due.Covered.more {s : State} {m n : Nat} (le : m ≤ n) : ∀ {o : Due}, o.Covered s m → o.Covered s n
  | .value _, ⟨k,e,h⟩ => ⟨k,e,Nat.le_trans h le⟩
  | .sum .., ⟨f,k,e,a,h⟩ => ⟨f,k,e,a,Nat.le_trans h le⟩

/-- With this much ether the contract has what the source says. -/
def Backs (p : Spec) (s : State) (ether : Nat) : Prop := ∀ o, p.owes = some o → o.due.Covered s ether

theorem Backs.more {p : Spec} {s : State} {m n : Nat} (h : p.Backs s m) (le : m ≤ n) : p.Backs s n := fun o e => (h o e).more le

/-- Only a source that says something about its ether has to show anything. -/
theorem Backs.known {p : Spec} {s : State} {ether : Nat} (h : p.owes ≠ none → p.Backs s ether) : p.Backs s ether :=
  fun o e => h (by rw [e]; nofun) o e

theorem Backs.free {p : Spec} (free : p.owes = none) (s : State) (n : Nat) : p.Backs s n := fun _ e => by rw [free] at e; cases e

/- ## Commit -/

/-- `first` marks the constructor, where nothing precedes the new state. -/
def Solution (p : Spec) (first : Bool) (us : List Update) (s t : State) : Prop :=
  Changes us s t ∧ Valid p t ∧ (first = true ∨ ∀ i ∈ p.invariants, i.rule.Keeps s t)

def Update.Prefers (u : Update) (t t' : State) (strict : Bool) : Prop :=
  let a := t u.table u.keys
  let b := t' u.table u.keys
  match u.delta with
  | .solve .least => if strict then a < b else a ≤ b
  | .solve .greatest => if strict then b < a else b ≤ a
  | _ => strict = false

/-- The only solution, or the one that is best in every requested place. -/
def Best (p : Spec) (first : Bool) (us : List Update) (s t : State) : Prop :=
  Solution p first us s t ∧ ∀ t', Solution p first us s t' →
    (∀ u ∈ us, u.Prefers t t' false) ∧ (t' = t ∨ ∃ u ∈ us, u.Prefers t t' true)

theorem Best.unique {p : Spec} {first : Bool} {us : List Update} {s a b : State}
    (ha : Best p first us s a) (hb : Best p first us s b) : a = b := by
  obtain ⟨weak,h⟩ := hb.2 a ha.1
  rcases h with h | ⟨u,hu,strict⟩
  · exact h
  have back := (ha.2 b hb.1).1 u hu
  revert strict back
  unfold Update.Prefers
  split <;> simp <;> omega

inductive Commit where
  | ok (state : State)
  | fail
  | stuck

open Classical in
/-- An uncovered debit, a value outside the type of its table and an unknown
    without a solution fail. A broken invariant or an ambiguous unknown is an
    error of the specification and never a reason to revert. -/
noncomputable def commit (p : Spec) (first : Bool) (s : State) (us : List Update) : Commit :=
  if us = [] ∧ first = false then .ok s
  else if us.any (fun u => clash (deltas us u.table u.keys)) then .stuck
  else if ¬ us.all (fun u => funded (deltas us u.table u.keys) (s u.table u.keys)) then .fail
  else if us.any (fun u => solved (deltas us u.table u.keys)) then
    if h : ∃ t, Best p first us s t then .ok h.choose
    else if ∃ t, Solution p first us s t then .stuck else .fail
  else
    let t := s.update us
    if ¬ Typed p.tables t then .fail
    else if Solution p first us s t then .ok t else .stuck

/- ## Transitions -/

structure Frame where
  state : State
  env : List Nat := []
  updates : List Update := []
  logs : List Log := []

namespace Frame
def eval (f : Frame) (c : Ctx) (e : Expr) : Option Nat := e.eval f.state c f.env
def evalAll (f : Frame) (c : Ctx) (es : List Expr) : Option (List Nat) := Spec.evalAll f.state c f.env es
def bind (f : Frame) (vs : List Nat) : Frame := {f with env := f.env ++ vs}
end Frame

/-- `said` is what the other contract said, if the reason stands behind a call. -/
def Reason.eval (p : Spec) (f : Frame) (c : Ctx) : Reason → (said : List UInt8) → Failure
  | .empty, _ => .empty
  | .invalid, _ => .invalid
  | .text m, _ => .text m
  | .passed, said => .passed said
  | .error name es, _ => ((do
      let vs ← f.evalAll c es
      let d ← p.errors.find? (·.name == name)
      if accepts d.inputs vs then some (Failure.error name vs) else none) : Option Failure).getD .empty

def Change.eval (f : Frame) (c : Ctx) : Change → Option Delta
  | .set e => .set <$> f.eval c e
  | .add e => .add <$> f.eval c e
  | .sub e => .sub <$> f.eval c e
  | .solve k => some (.solve k)

open Classical in
noncomputable def Step.run (p : Spec) (first : Bool) (c : Ctx) (f : Frame) (next : Frame → Flow) :
    Step → Flow
  | .bind e => match f.eval c e with
    | some v => next (f.bind [v])
    | none => .fail .empty
  | .choose k test =>
    let holds := fun n => test.True f.state c (f.env ++ [n])
    if h : ∃ n, k.Picks holds n then next (f.bind [h.choose])
    else if k = .only ∧ ∃ n, holds n then .stuck else .fail .empty
  | .require test why => match f.eval c test with
    | none => .fail .empty
    | some 0 => .fail (why.eval p f c [])
    | some _ => next f
  | .write table keys change => match f.evalAll c keys, change.eval f c with
    | some ks, some d => next {f with updates := f.updates ++ [⟨table,ks,d⟩]}
    | _, _ => .fail .empty
  | .emit event es => match f.evalAll c es, p.events.find? (·.name == event) with
    | some vs, some d =>
      if accepts (d.inputs.map Prod.fst) vs then next {f with logs := f.logs ++ [⟨event,vs⟩]}
      else .fail .empty
    | _, _ => .fail .empty
  | .call target sig es value trust during why =>
    match f.eval c target, f.evalAll c es, f.eval c value with
    | some a, some vs, some v =>
      if ¬ (accepts sig.inputs vs ∧ v < 2^256) then .fail .empty else
      let answer (g : Frame) : Reply → Flow
        | .returned rs => if accepts sig.outputs rs then next (g.bind rs) else .fail (why.eval p f c [])
        | .failed said => .fail (why.eval p f c said)
      if during = [] then
        .call (.call a v sig vs trust) none fun _ r => answer f r
      else match commit p first f.state f.updates with
        | .ok t => .call (.call a v sig vs trust) (some ⟨t,during⟩) fun s r =>
            answer {f with state := s, updates := []} r
        | .fail => .fail .empty
        | .stuck => .stuck
    | _, _, _ => .fail .empty
  | .send target value gas during why => match f.eval c target, f.eval c value with
    | some a, some v =>
      if 2^256 ≤ v then .fail .empty else
      let answer (g : Frame) : Reply → Flow
        | .returned _ => next g
        | .failed said => .fail (why.eval p f c said)
      if during = [] then .call (.send a v gas) none fun _ r => answer f r
      else match commit p first f.state f.updates with
        | .ok t => .call (.send a v gas) (some ⟨t,during⟩) fun s r => answer {f with state := s, updates := []} r
        | .fail => .fail .empty
        | .stuck => .stuck
    | _, _ => .fail .empty
  | .create name inputs es value why => match f.evalAll c es, f.eval c value with
    | some vs, some v =>
      if ¬ (accepts inputs vs ∧ v < 2^256) then .fail .empty else
      .call (.create name inputs vs v) none fun _ r => match r with
        -- no contract has the address zero
        | .returned [a] => if a ≠ 0 ∧ a < 2^160 then next (f.bind [a]) else .fail (why.eval p f c [])
        | r => .fail (why.eval p f c r.said)
    | _, _ => .fail .empty

/-- `back` continues after `return`, `next` after the end of the block. -/
noncomputable def Body.run (p : Spec) (first : Bool) (c : Ctx) :
    Body → Frame → (List Nat → Frame → Flow) → (Frame → Flow) → Flow
  | .stop, f, _, next => next f
  | .ret es, f, back, _ => match f.evalAll c es with
    | some vs => back vs f
    | none => .fail .empty
  | .step _ _ s rest, f, back, next => s.run p first c f fun g => rest.run p first c g back next
  | .branch _ test yes no rest, f, back, next =>
    let join := fun g : Frame => rest.run p first c {g with env := f.env} back next
    match f.eval c test with
    | none => .fail .empty
    | some 0 => no.run p first c f back join
    | some _ => yes.run p first c f back join
  | .inline _ _ _ args body rest, f, back, next =>
    let after := fun vs (g : Frame) => rest.run p first c {g with env := f.env ++ vs} back next
    match f.evalAll c args with
    | none => .fail .empty
    | some vs => body.run p first c {f with env := vs} after (after [])

noncomputable def finish (p : Spec) (first : Bool) (outputs : List Slot) (vs : List Nat) (f : Frame) : Flow :=
  if ¬ accepts outputs vs then .fail .empty
  else match commit p first f.state f.updates with
    | .ok t => .done ⟨t,vs,f.logs⟩
    | .fail => .fail .empty
    | .stuck => .stuck

/-- A decoded call. Bad arguments and unexpected ether are rejected first. -/
noncomputable def Method.flow (p : Spec) (first : Bool) (m : Method) (s : State) (c : Ctx)
    (args : List Nat) : Flow :=
  if ¬ accepts m.inputs args then .fail .empty
  else if c.value ≠ 0 ∧ m.payable = false then .fail .empty
  else m.body.run p first c {state := s, env := args} (finish p first m.outputs)
    (finish p first m.outputs [])

end Spec

/-- Calldata as the contract sees it. -/
inductive Spec.Input where
  | method (signature : String) (args : List Nat)
  /-- Empty calldata, and with `receive any()` also calldata that names no method. -/
  | plain
  /-- Arguments that do not decode, or no such method. -/
  | invalid
  deriving Repr, DecidableEq

/-- An entry outside any running call of this contract. -/
noncomputable def Spec.enter (p : Spec) (s : Spec.State) (c : Spec.Ctx) : Spec.Input → Spec.Flow
  | .invalid => .fail .empty
  | .plain => match p.receive with
    | some m => m.flow p false s c []
    | none => .fail .empty
  | .method sig args => match p.methods.find? (·.canonical == sig) with
    | some m => m.flow p false s c args
    | none => .fail .empty

noncomputable def Spec.create (p : Spec) (c : Spec.Ctx) (args : List Nat) : Spec.Flow :=
  p.creation.flow p true Spec.State.empty c args

/-- The method that the calldata names. -/
def Spec.found (p : Spec) : Spec.Input → Option Spec.Method
  | .method sig _ => p.methods.find? (·.canonical == sig)
  | .plain => p.receive
  | .invalid => none

/-- An entry while a call of this contract is running. Only the methods of an
    open window are available. The method for plain ether is called `receive`. -/
noncomputable def Spec.reenter (p : Spec) (window : Option Spec.Window) (s : Spec.State) (c : Spec.Ctx)
    (i : Spec.Input) : Spec.Flow :=
  match window with
  | some w => if (p.found i).any (w.methods.contains ·.name) then p.enter s c i else .fail .empty
  | none => .fail .empty

end Hence.Core
