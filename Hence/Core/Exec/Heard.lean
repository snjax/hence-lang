import Hence.Core.Exec.Package
import Hence.Core.Sound.Calls
import Hence.Core.Sound.Says

/-! What is to be shown about a path that calls other contracts. The calls that
the code made must be the requests of the specification, in the same order, and
the specification goes on with the answers that the code received. -/
namespace Hence.Core.Exec
open EVM World World.Execution

/-- What the talk with the entry `x` was about. -/
def Sent.asks (σ : Val) [Hash] (x : Sent) : World.Kind × Nat × EVM.Bytes :=
  (if x.static then .staticCall else .call (x.value.den σ),x.target.den σ % 2^160,x.data.den σ)

/-- The logs that the frame wrote before the last of these calls. -/
def logged (σ : Val) [Hash] (xs : List Sent) : List EVM.Storage.Log :=
  xs.flatMap fun x => x.logs.reverse.map (SLog.den σ)

/-- A call as the caller knows it afterwards. -/
structure Heard where
  asks : World.Kind × Nat × EVM.Bytes
  /-- The word that CALL or CREATE leaves on the stack. -/
  ok : Nat
  /-- The length of the target's code after the call. -/
  code : Nat
  data : EVM.Bytes
  /-- The package that a CREATE asks for. Then `asks` has the ether and the encoded arguments. -/
  made : Option String := none

/-- It carries this request. -/
def Heard.Meets (x : Heard) : Spec.Request → Prop
  | .create name inputs args value => x.made = some name ∧ x.asks = (.call value,0,Abi.encode inputs args)
  | q => x.made = none ∧ Abi.sent q = some x.asks

/-- What the specification makes of the answer. -/
def Heard.reply (x : Heard) : Spec.Request → Spec.Reply
  | .call _ _ sig _ _ =>
    if x.ok = 0 ∨ x.code = 0 ∧ (x.data = [] ∨ sig.outputs = []) then .failed
    else ((Abi.results sig.outputs x.data).map .returned).getD .failed
  | .send .. => if x.ok = 0 then .failed else .returned []
  | .create .. => if x.ok = 0 then .failed else .returned [x.ok]

def Sent.heard (σ : Val) [Hash] (x : Sent) : Heard :=
  ⟨x.asks σ,σ.var x.id,σ.var (x.id+1),σ.reply x.id,x.made⟩

/-- The calls of a path are the requests of a flow, in order. `g` is the rest
of the flow after them. All methods are closed during each call, so the state
that the specification continues with does not matter. -/
inductive Follows : Spec.Flow → List Heard → Spec.Flow → Prop
  | nil (g : Spec.Flow) : Follows g [] g
  | call {q : Spec.Request} {k : Spec.State → Spec.Reply → Spec.Flow} {x : Heard} {xs : List Heard}
      {g : Spec.Flow} (s : Spec.State) (sends : x.Meets q)
      (tail : Follows (k s (x.reply q)) xs g) : Follows (.call q none k) (x :: xs) g

/-- Along the flow, `says` is true of each answer, as the code sees them. -/
def Kept (says : Says) : Spec.Flow → List Heard → Prop
  | .call q none k, x :: xs => x.Meets q → says q (x.reply q) ∧ ∀ s, Kept says (k s (x.reply q)) xs
  | _, _ => True

theorem Kept.nil {says : Says} (f : Spec.Flow) : Kept says f [] := by
  cases f with
  | call q w k => cases w <;> trivial
  | done | fail | stuck => trivial

/-- The calls of a leaf in order. -/
def Leaf.calls (l : Leaf) : List Sent := l.state.sent.reverse

def Leaf.heard (σ : Val) [Hash] (l : Leaf) : List Heard := l.calls.map (·.heard σ)

/-- `Fulfills` for a path with calls. -/
def Leaf.Obeys (P : Package) [Hash] (l : Leaf) (σ : Val) (s : Spec.State) : Prop :=
  let i := Abi.input P.spec σ.frame.data
  let flow := P.spec.enter s (ctx σ.base σ.frame) i
  match l.kind with
  | .fault => σ.frame.readOnly = true ∧ writes P.spec i = true
  -- The failure may be certain already after some of the calls.
  | .reverted => ∃ why n g, Follows flow ((l.heard σ).take n) g ∧ g.Fails why ∧
      l.data.den σ = Abi.failure P.spec why
  | .returned => ∃ r, Follows flow (l.heard σ) (.done r) ∧
      l.data.den σ = Abi.encode (Abi.outputs P.spec i) r.values ∧
      logged σ l.calls ++ l.state.logs.reverse.map (SLog.den σ) =
        r.logs.map (Abi.log P.spec σ.frame.owner.val) ∧
      Storage.Represents P.layout σ.asked (l.state.writes.over σ (σ.store 0)) (P.cells r.state)

/-- What is known when a frame starts and nothing else of the contract is running. -/
structure _root_.Hence.Core.Package.Free (P : Package) (σ : Val) (s : Spec.State) : Prop where
  /-- The lock is open. -/
  lock : ∀ g, P.guard = some g → σ.tstore 0 g = 0
  /-- A history reaches only states within the limits. -/
  limits : ∀ l ∈ P.limits, l.Holds s

/-- What is known about the answers that the path received. -/
def Leaf.Told (P : Package) [Hash] (l : Leaf) (σ : Val) (s : Spec.State) : Prop :=
  Kept P.says (P.spec.enter s (ctx σ.base σ.frame) (Abi.input P.spec σ.frame.data)) (l.heard σ)

/-- What is to be shown about a path of an entry between two calls of the
contract. Then the lock is open. -/
def Leaf.Fine (P : Package) (l : Leaf) : Prop :=
  ∀ [Hash] (σ : Val) (s : Spec.State), l.Assumes P σ s → P.Free σ s → l.Told P σ s → l.Obeys P σ s

/-- The path knows the lock: `some true` if it is taken. -/
def Sym.lock (g : Nat) (s : Sym) : Option Bool :=
  let e := W.tsel 0 (.lit g)
  s.path.findSome? fun f => match f with
    | .test w b => if w = e then some b else match w with
      | .var i => if .name i e ∈ s.path then some b else none
      | _ => none
    | _ => none

/-- Checked by computation. The lock is open again at the end, and nobody gets
past it while it is taken. -/
def Leaf.locked (guard : Option Nat) (l : Leaf) : Bool :=
  match guard with
  | none => l.state.twrites.isEmpty
  | some g => g < modulus && (l.kind != .returned || l.state.twrites.isEmpty ||
      l.state.twrites.all (fun w => w.1.num? = some g) && l.state.twrites.latest g = some 0) &&
    (l.state.lock g = some false || l.kind = .reverted && l.data.isEmpty)

/-- The path is only taken while the contract is locked. -/
def Leaf.held (guard : Option Nat) (l : Leaf) : Bool :=
  match guard with
  | none => false
  | some g => g < modulus && l.state.lock g = some true

/-- Checked by computation. The path has found the lock open. -/
def Leaf.free (guard : Option Nat) (l : Leaf) : Bool :=
  match guard with
  | none => true
  | some g => g < modulus && l.state.lock g = some false

/-- What is to be shown about a path that ends at the head of a loop. -/
def Leaf.Owes (P : Package) (l : Leaf) (g : Owed) : Prop :=
  ∀ [Hash] (σ : Val) (s : Spec.State), l.Assumes P σ s → P.Free σ s → g.holds σ

def Leaf.Proved (P : Package) (l : Leaf) : Prop :=
  match l.owed with | none => l.Fine P | some g => l.Owes P g

/-- What a certificate says about a path besides its price. -/
def Leaf.Settled (P : Package) (l : Leaf) : Prop :=
  match l.owed with
  | none => l.locked P.guard = true ∧ (l.held P.guard = true ∨ l.Fine P)
  | some g => l.free P.guard = true ∧ l.Owes P g

/-! ### A path without calls -/

variable [H : Hash] {P : Package} {l : Leaf} {σ : Val} {s : Spec.State}

theorem Leaf.Fine.good (fine : l.Fine P) (none_ : P.guard = none) (any : P.limits = []) (alone : l.state.sent = []) : l.Good P := by
  intro H σ s h
  have empty : l.heard σ = [] := by unfold Leaf.heard Leaf.calls; rw [alone]; rfl
  have := fine σ s h ⟨fun g e => by rw [none_] at e; contradiction,fun l m => by rw [any] at m; cases m⟩ (by unfold Leaf.Told; rw [empty]; exact .nil _)
  have none_ : l.calls = [] := by unfold Leaf.calls; rw [alone]; rfl
  have quiet : l.heard σ = [] := empty
  unfold Leaf.Obeys at this
  unfold Leaf.Fulfills
  dsimp only at this ⊢
  cases kind : l.kind <;> rw [kind] at this <;> dsimp only at this ⊢
  · obtain ⟨r,follows,data,logs,state⟩ := this
    rw [quiet] at follows
    rw [none_] at logs
    refine ⟨r,?_,data,logs,state⟩
    generalize P.spec.enter s _ _ = f at follows
    generalize e : Spec.Flow.done r = g at follows
    cases follows; rfl
  · obtain ⟨why,n,g,follows,fails,data⟩ := this
    rw [quiet,List.take_nil] at follows
    generalize P.spec.enter s _ _ = f at follows ⊢
    cases follows; exact ⟨why,fails,data⟩
  · exact this

end Hence.Core.Exec
