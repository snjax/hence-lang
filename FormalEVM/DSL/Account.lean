import FormalEVM.DSL.Cell

/- One Nat field of an entity indexed by its owner's address. A getter
   can inspect any owner. An update can refer only to the immediate
   caller and one uint argument. Neither EVM nor parser is imported. -/
namespace FormalEVM.DSL.Account

abbrev binary := Cell.binary
abbrev outcome := Cell.outcome

/-- Input zero of the arithmetic formula denotes the caller's field.
    Input one is the ABI argument, whose actual ABI index is zero. -/
def bind (slot : String) : Expr → Expr
  | .arg 0 => .field slot .sender
  | .arg 1 => .arg 0
  | .add a b => .add (bind slot a) (bind slot b)
  | .sub a b => .sub (bind slot a) (bind slot b)
  | .mul a b => .mul (bind slot a) (bind slot b)
  | .div a b => .div (bind slot a) (bind slot b)
  | e => e

/-- Formula extraction for the producer. The shape proof separately
    checks the complete AST, including owner identity and all effects. -/
def unbind (slot : String) : Expr → Option Expr
  | .field s .sender => if s = slot then some (.arg 0) else none
  | .arg 0 => some (.arg 1)
  | .lit n => some (.lit n)
  | .add a b => return .add (← unbind slot a) (← unbind slot b)
  | .sub a b => return .sub (← unbind slot a) (← unbind slot b)
  | .mul a b => return .mul (← unbind slot a) (← unbind slot b)
  | .div a b => return .div (← unbind slot a) (← unbind slot b)
  | _ => none

def getter (slot viewName : String) : Method :=
  {name := viewName, inputs := [.address], output := .uint, mutability := .view,
   result := .field slot (.arg 0)}

def setter (slot updateName : String) (e : Expr) (guarded : Bool) : Method :=
  let n := bind slot e
  let user : Rule := {clause := .check .sender}
  let check : Rule := {clause := .check n}
  let bound : Rule := {clause := .require (.le n (.sub (.lit (2^256)) (.lit 1))) none}
  let write : Rule := {clause := .write (.field slot .sender) (.assign n)}
  {name := updateName, inputs := [.uint], output := .uint, mutability := .nonpayable,
   body := if guarded then [user,check,bound,write] else [user,check,write], result := n}

/-- The surface entity name is erased by elaboration. The indexed field,
    types, method order, use of msg.sender and optional range check remain. -/
def Shape (c : Contract) (slot viewName updateName : String) (e : Expr)
    (guarded : Bool := false) : Prop :=
  c.valid = true ∧ viewName ≠ updateName ∧ binary e = true ∧
    c = {name := c.name, fields := [slot],
         methods := [getter slot viewName,setter slot updateName e guarded]}

instance (c : Contract) (s v u : String) (e : Expr) (g : Bool) :
    Decidable (Shape c s v u e g) := by unfold Shape; infer_instance

def put (s : State) (slot : String) (sender n : Nat) : State :=
  fun k => if k = .field slot sender then n else s k

def after (s : State) (slot : String) (sender y : Nat) (static : Bool) (e : Expr)
    (guarded : Bool := false) : State :=
  match (Cell.outcome (s (.field slot sender)) y static e guarded).result with
  | .success n => put s slot sender n
  | .failure _ => s

variable {c : Contract} {slot viewName updateName : String} {e : Expr}
  {who y n sender : Nat} {s next : State} {out : Outcome} {static guarded : Bool}

theorem unbind_bind (slot : String) (ok : binary e = true) :
    unbind slot (bind slot e) = some e := by
  induction e with
  | arg i => match i with
    | 0 | 1 => simp [bind,unbind]
    | i+2 => simp [binary,Cell.binary] at ok
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb =>
    simp [binary,Cell.binary] at ok
    simp [bind,unbind,ha ok.1,hb ok.2]
  | _ => simp_all [binary,Cell.binary,bind,unbind]

theorem eval_bind (ok : binary e = true) (s : State) (slot : String) (y sender : Nat)
    (static : Bool) :
    (bind slot e).eval {args := [y],sender,read := s,static} =
      e.eval {args := [s (.field slot sender),y]} := by
  induction e with
  | arg i => match i with
    | 0 | 1 => rfl
    | i+2 => simp [binary,Cell.binary] at ok
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb =>
    simp [binary,Cell.binary] at ok
    simp only [bind,Expr.eval,ha ok.1,hb ok.2]
  | _ => simp_all [binary,Cell.binary,bind,Expr.eval]

theorem equations :
    Equations [.assign (.field slot sender) n] s next ↔ next = put s slot sender n := by
  constructor
  · intro h
    funext k
    by_cases same : .field slot sender = k
    · subst k
      simpa [put,equation,Equation.holds,Update.target] using h (.field slot sender)
    · simpa [put,Ne.symm same] using h.frame (k := k) (by simp [Update.target,same])
  · rintro rfl k
    by_cases same : .field slot sender = k
    · subst k
      simp [put,equation,Equation.holds,Update.target]
    · simp [put,equation,Equation.holds,Update.target,same,Ne.symm same]

theorem after_frame {k : Key} (other : k ≠ .field slot sender) :
    after s slot sender y static e guarded k = s k := by
  unfold after
  cases (Cell.outcome (s (.field slot sender)) y static e guarded).result <;> simp [put,other]

theorem after_other (other : who ≠ sender) :
    after s slot sender y static e guarded (.field slot who) = s (.field slot who) :=
  after_frame (by simp [other])

variable (shape : Shape c slot viewName updateName e guarded)
include shape

theorem Shape.valid : c.valid = true := shape.1
theorem Shape.formula : binary e = true := shape.2.2.1
theorem Shape.methods :
    c.methods = [getter slot viewName,setter slot updateName e guarded] :=
  congrArg Contract.methods shape.2.2.2

theorem Shape.get : c.method viewName = some (getter slot viewName) := by
  simp [Contract.method,shape.methods,getter]

theorem Shape.set : c.method updateName = some (setter slot updateName e guarded) := by
  simp [Contract.method,shape.methods,getter,setter,shape.2.1]

theorem Shape.invariant (s : State) : c.invariant s :=
  Contract.stateless_invariant (congrArg Contract.addresses shape.2.2.2)
    (congrArg Contract.invariants shape.2.2.2) s

theorem initializes (hs : Ty.address.fits sender = true) :
    c.initializes sender [] out next ↔ out = {result := .success 0} ∧ next = empty := by
  have creation : c.creation = [] := congrArg Contract.creation shape.2.2.2
  have run : c.initializer.execute {sender} [] = some {result := .success 0} := by
    rw [Contract.initializer,creation]; rfl
  simp [Contract.initializes,shape.valid,hs,run,Plan.realizes,Equations.nil_iff,shape.invariant]

theorem read (hs : Ty.address.fits sender = true) (hw : Ty.address.fits who = true)
    (fit : Ty.uint.fits (s (.field slot who)) = true) :
    c.admits viewName {args := [who],sender,read := s,static} [] out next ↔
      out = {result := .success (s (.field slot who))} ∧ next = s := by
  have args : (getter slot viewName).toSignature.accepts [who] = true := by
    simp [getter,Signature.accepts,hw]
  rw [Contract.admits_pure_iff shape.valid shape.get rfl args hs (shape.invariant s)]
  simp [Method.outputValue,getter,Expr.output,Expr.eval,fit,Outcome.ofValue]

theorem read_unfit (hs : Ty.address.fits sender = true) (hw : Ty.address.fits who = true)
    (fit : Ty.uint.fits (s (.field slot who)) = false) :
    c.admits viewName {args := [who],sender,read := s,static} [] out next ↔
      out = {result := .failure .empty} ∧ next = s := by
  have args : (getter slot viewName).toSignature.accepts [who] = true := by
    simp [getter,Signature.accepts,hw]
  rw [Contract.admits_pure_iff shape.valid shape.get rfl args hs (shape.invariant s)]
  simp [Method.outputValue,getter,Expr.output,Expr.eval,fit,Outcome.ofValue]

theorem read_bad_address (hs : Ty.address.fits sender = true) (hw : Ty.address.fits who = false) :
    c.admits viewName {args := [who],sender,read := s,static} [] out next ↔
      out = {result := .failure .empty} ∧ next = s := by
  simp [Contract.admits,shape.valid,hs,shape.invariant,shape.get,getter,Method.execute,
    Signature.accepts,hw,Plan.realizes,eq_comm (a := s) (b := next)]

theorem update (hs : Ty.address.fits sender = true) (hy : Ty.uint.fits y = true) :
    c.admits updateName {args := [y],sender,read := s,static} [] out next ↔
      out = Cell.outcome (s (.field slot sender)) y static e guarded ∧
      next = after s slot sender y static e guarded := by
  have eval := eval_bind shape.formula s slot y sender static
  simp only [Contract.admits,shape.valid,hs,shape.invariant,shape.set,true_and]
  cases value : e.eval {args := [s (.field slot sender),y]} with
  | none =>
    cases guarded <;>
      simp [setter,Method.execute,Signature.accepts,hy,Frame.step,Frame.apply,enabled,
        Frame.fail,eval,value,Frame.close,Plan.realizes,Cell.outcome,after,eq_comm (a := s) (b := next),
        Expr.eval]
  | some n =>
    have high : 2^256 ≤ n ↔ ¬ n < 2^256 := by omega
    have bound : n ≤ 2^256 - 1 ↔ n < 2^256 := by omega
    cases static <;> cases guarded <;> by_cases fit : n < 2^256 <;>
      simp [setter,Method.execute,Signature.accepts,hy,Frame.step,Frame.apply,enabled,
        Frame.fail,eval,value,Frame.close,Plan.realizes,Cell.outcome,after,eq_comm (a := s) (b := next),
        Expr.eval,Expr.key,Change.update,underfunded,equation,Equation.underfunded,Update.target,
        Method.outputValue,Expr.output,show Ty.uint.fits n = decide (n < 2^256) from rfl,
        Failure.fromNotice,equations,shape.invariant,high,bound,fit,show 1 ≤ 2^256 by decide,
        -Nat.reducePow,-Nat.reduceSub]

theorem update_bad_argument (hs : Ty.address.fits sender = true) (hy : Ty.uint.fits y = false) :
    c.admits updateName {args := [y],sender,read := s,static} [] out next ↔
      out = {result := .failure .empty} ∧ next = s := by
  simp [Contract.admits,shape.valid,hs,shape.invariant,shape.set,setter,Method.execute,
    Signature.accepts,hy,Plan.realizes,eq_comm (a := s) (b := next)]

/-- Isolation holds even for malformed uint arguments and static calls. -/
theorem update_frame {k : Key}
    (h : c.admits updateName {args := [y],sender,read := s,static} [] out next)
    (other : k ≠ .field slot sender) : next k = s k := by
  cases valid : Ty.uint.fits y with
  | false => rw [((update_bad_argument shape h.2.1 valid).mp h).2]
  | true =>
    rw [((update shape h.2.1 valid).mp h).2]
    exact after_frame other

omit shape

/-- Every formula admitted by this contract has unambiguous failure
    semantics for simultaneous static writes and range overflow. -/
def Precise (c : Contract) : Prop :=
  ∀ slot v u expr guarded, Shape c slot v u expr guarded →
    guarded = true ∨ ∀ x y n, x < 2^256 → y < 2^256 →
      expr.eval {args := [x,y]} = some n → n < 2^256

theorem Shape.precise (h : Shape c slot viewName updateName e guarded)
    (pre : guarded = true ∨ ∀ x y n, x < 2^256 → y < 2^256 →
      e.eval {args := [x,y]} = some n → n < 2^256) : Precise c := by
  intro t a b f g other
  have eq : [t] = [slot] := (congrArg Contract.fields other.2.2.2).symm.trans
    (congrArg Contract.fields h.2.2.2)
  have same := other.methods.symm.trans h.methods
  simp only [List.cons.injEq,and_true] at eq same
  subst t
  have result : bind slot f = bind slot e := congrArg Method.result same.2
  have names := congrArg (unbind slot) result
  rw [unbind_bind _ other.formula,unbind_bind _ h.formula] at names
  have ef := Option.some.inj names
  have sizes := congrArg (fun m => m.body.length) same.2
  have mode : g = guarded := by
    cases g <;> cases guarded <;> first | rfl | simp [setter] at sizes
  rw [ef,mode]
  exact pre

theorem guardedPrecise (h : Shape c slot viewName updateName e true) : Precise c :=
  h.precise (.inl rfl)

end FormalEVM.DSL.Account
