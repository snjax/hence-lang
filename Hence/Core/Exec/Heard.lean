import Hence.Core.Exec.Lock
import Hence.Core.Sound.Kept
import Hence.Core.Sound.Says
import Hence.Core.Spec.Keyed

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
  /-- The methods that were open meanwhile, and the tables afterwards. -/
  during : List String := []
  state : Spec.State := fun _ _ => 0
  /-- The package that a CREATE asks for. Then `asks` has the ether and the encoded arguments. -/
  made : Option String := none
  /-- The gas that the CALL named, if it was a constant. -/
  gas : Option Nat := none

/-- It carries this request. Only a send with `gas` takes a CALL that names a constant, and then at most so much. -/
def Heard.Meets (x : Heard) : Spec.Request → Prop
  | .create name inputs args value => x.made = some name ∧ x.asks = (.call value,0,Abi.encode inputs args)
  | .send target value (some g) => x.made = none ∧ x.asks = (.call value,target,[]) ∧ ∃ c, x.gas = some c ∧ c ≤ g
  | q => x.made = none ∧ x.gas = none ∧ Abi.sent q = some x.asks

theorem Heard.Meets.made_send {x : Heard} {t v : Nat} {g : Option Nat} (h : x.Meets (.send t v g)) : x.made = none := by
  cases g <;> exact h.1

theorem Heard.meets {x : Heard} {q : Spec.Request} (made : x.made = none) (gas : x.gas = none)
    (sends : Abi.sent q = some x.asks) : x.Meets q := by
  cases q with
  | create => cases sends
  | call => exact ⟨made,gas,sends⟩
  | send _ _ g => cases g with
    | none => exact ⟨made,gas,sends⟩
    | some => cases sends

/-- A CALL that asks for `a` and names the gas `g`, or passes on all of it, carries this request. -/
def Carries (a : World.Kind × Nat × EVM.Bytes) (g : Option Nat) : Spec.Request → Prop
  | .send target value (some most) => a = (.call value,target,[]) ∧ ∃ c, g = some c ∧ c ≤ most
  | q => g = none ∧ Abi.sent q = some a

theorem Carries.meets {x : Heard} {q : Spec.Request} (made : x.made = none) (h : Carries x.asks x.gas q) : x.Meets q := by
  cases q with
  | create => cases h.2
  | call => exact ⟨made,h⟩
  | send _ _ g => cases g with
    | none => exact ⟨made,h⟩
    | some => exact ⟨made,h⟩

/-- What the specification makes of the answer. -/
def Heard.reply (x : Heard) : Spec.Request → Spec.Reply
  | .call _ _ sig _ _ =>
    if x.ok = 0 then .failed x.data else
    if x.code = 0 ∧ (x.data = [] ∨ sig.outputs = []) then .failed []
    else ((Abi.results sig.outputs x.data).map fun vs => .returned (Abi.cuts sig.wide sig.outputs vs)).getD (.failed [])
  | .send .. => if x.ok = 0 then .failed x.data else .returned []
  | .create .. => if x.ok = 0 then .failed x.data else .returned [x.ok]

def Sent.heard (σ : Val) [Hash] (x : Sent) : Heard :=
  ⟨x.asks σ,σ.var x.id,σ.var (x.id+1),σ.reply x.id,x.during,σ.state x.id,x.made,x.gas⟩

/-- The calls of a path are the requests of a flow, in order. `g` is the rest
of the flow after them. The same methods are open during each call, and the
specification goes on with the tables that the call left behind. If nothing was
open it ignores them. -/
inductive Follows : Spec.Flow → List Heard → Spec.Flow → Prop
  | nil (g : Spec.Flow) : Follows g [] g
  | call {q : Spec.Request} {k : Spec.State → Spec.Reply → Spec.Flow} {x : Heard} {xs : List Heard}
      {g : Spec.Flow} (shut : x.during = []) (sends : x.Meets q)
      (tail : Follows (k x.state (x.reply q)) xs g) : Follows (.call q none k) (x :: xs) g
  | window {q : Spec.Request} {w : Spec.Window} {k : Spec.State → Spec.Reply → Spec.Flow} {x : Heard}
      {xs : List Heard} {g : Spec.Flow} (some_ : x.during ≠ []) (same : w.methods = x.during)
      (sends : x.Meets q) (tail : Follows (k x.state (x.reply q)) xs g) :
      Follows (.call q (some w) k) (x :: xs) g

theorem Follows.unique {f g h : Spec.Flow} {xs : List Heard} (a : Follows f xs g) (b : Follows f xs h) : g = h := by
  induction a with
  | nil => cases b; rfl
  | call _ _ _ ih => cases b with | call _ _ t => exact ih t
  | window _ _ _ _ ih => cases b with | window _ _ _ t => exact ih t

theorem Follows.append {f g h : Spec.Flow} {xs ys : List Heard} (a : Follows f xs g) (b : Follows g ys h) :
    Follows f (xs ++ ys) h := by
  induction a with
  | nil => exact b
  | call shut sends _ ih => exact .call shut sends (ih b)
  | window some_ same sends _ ih => exact .window some_ same sends (ih b)

/-- The specification leaves the same methods open during this call. -/
def Heard.Under (x : Heard) : Option Spec.Window → Prop
  | none => x.during = []
  | some w => x.during ≠ [] ∧ w.methods = x.during

/-- Along the flow, `says` is true of each answer, as the code sees them. -/
def Sincere (says : Says) : Spec.Flow → List Heard → Prop
  | .call q w k, x :: xs => x.Under w → x.Meets q → says q (x.reply q) ∧ Sincere says (k x.state (x.reply q)) xs
  | _, _ => True

theorem Sincere.nil {says : Says} (f : Spec.Flow) : Sincere says f [] := by cases f <;> trivial

/-- What is known about the later answers, once the specification has come through the first ones. -/
theorem Sincere.after {says : Says} {f g : Spec.Flow} {xs ys : List Heard} (to : Follows f xs g)
    (h : Sincere says f (xs ++ ys)) : Sincere says g ys := by
  induction to with
  | nil => exact h
  | call shut sends _ ih => exact ih (h shut sends).2
  | window some_ same sends _ ih => exact ih (h ⟨some_,same⟩ sends).2

/-- Along the flow, others have left alone what the open methods cannot write. -/
def Stays (p : Core.Spec) : Spec.Flow → List Heard → Prop
  | .call q w k, x :: xs => (∀ u, w = some u → p.Stills u.methods u.state x.state) ∧ Stays p (k x.state (x.reply q)) xs
  | _, _ => True

theorem Stays.nil {p : Core.Spec} (f : Spec.Flow) : Stays p f [] := by cases f <;> trivial

theorem Stays.append {p : Core.Spec} {f g : Spec.Flow} {xs ys : List Heard} (to : Follows f xs g) (a : Stays p f xs)
    (b : Stays p g ys) : Stays p f (xs ++ ys) := by
  induction to with
  | nil => exact b
  | call _ _ _ ih | window _ _ _ _ ih => exact ⟨a.1,ih a.2 b⟩

theorem Follows.split {f h : Spec.Flow} {xs ys : List Heard} (to : Follows f (xs ++ ys) h) :
    ∃ g, Follows f xs g ∧ Follows g ys h := by
  induction xs generalizing f with
  | nil => exact ⟨f,.nil f,to⟩
  | cons x xs ih =>
    cases to with
    | call shut sends tail => obtain ⟨g,a,b⟩ := ih tail; exact ⟨g,.call shut sends a,b⟩
    | window some_ same sends tail => obtain ⟨g,a,b⟩ := ih tail; exact ⟨g,.window some_ same sends a,b⟩

/-- The calls of a leaf in order. -/
def Leaf.calls (l : Leaf) : List Sent := l.state.sent.reverse

def Leaf.heard (σ : Val) [Hash] (l : Leaf) : List Heard := l.calls.map (·.heard σ)

/-- What an entry in the state `s` does by the specification. -/
noncomputable def _root_.Hence.Core.Package.entered (P : Package) (σ : Val) (s : Spec.State) : Spec.Flow :=
  P.spec.enter s (ctx σ.base σ.frame) (Abi.input P.spec σ.frame.data)

/-- The number of the newest call, or 0 for the beginning of the frame. -/
def newest : List Sent → Nat
  | [] => 0
  | x :: _ => x.id

/-- What is left of `b` wei for others to see while `v` wei are paid. The EVM refuses to pay more than there is. -/
def unspent (b v : Nat) : Nat := if v ≤ b then b-v else b

/-- What the calls left of the contract's ether. If no method was open, then nobody but the frame can have spent any. If
some were, then the tables that they left are covered. -/
def Spent (P : Package) [Hash] (σ : Val) : List Sent → Prop
  | [] => True
  | x :: xs => Spent P σ xs ∧ if x.during = [] then σ.balance (newest xs) ≤ σ.balance x.id + x.value.den σ else
      P.spec.Backs (σ.state x.id) (σ.balance x.id)

/-- What is known after calls that left methods open: the tables make sense, and
the specification came as far as this call. The newest call is the first. -/
def Past (P : Package) [Hash] (σ : Val) (f : Spec.Flow) : List Sent → Prop
  | [] => True
  | x :: xs => Past P σ f xs ∧ (x.during ≠ [] →
      Storage.Represents P.layout σ.asked (σ.store x.id) (P.cells (σ.state x.id)) σ.left ∧
      P.Right (σ.buf .code) (σ.state x.id) ∧ (∃ g, Follows f ((x :: xs).reverse.map (·.heard σ)) g) ∧
      Stays P.spec f ((x :: xs).reverse.map (·.heard σ))) ∧ (P.spec.owes ≠ none →
      if x.during = [] then σ.balance (newest xs) ≤ σ.balance x.id + x.value.den σ else P.spec.Backs (σ.state x.id) (σ.balance x.id))

/-- The calls that are over, the newest first. A path that ends at a call that
leaves methods open says nothing yet about this call. -/
def Leaf.past (l : Leaf) : List Sent := match l.owed with | some .window => l.state.sent.tail | _ => l.state.sent

/-- What a condition may use about the contract's ether. -/
def Leaf.Spends (P : Package) [Hash] (l : Leaf) (σ : Val) : Prop := P.spec.owes ≠ none → Spent P σ l.past

/-- The calls up to the last one that left methods open. -/
def Leaf.before (l : Leaf) : List Sent := (l.past.dropWhile (·.during.isEmpty)).reverse

/-- The calls after that. -/
def Leaf.since (l : Leaf) : List Sent := (l.past.takeWhile (·.during.isEmpty)).reverse

theorem Leaf.past_split (l : Leaf) : l.past.reverse = l.before ++ l.since := by
  unfold before since
  rw [← List.reverse_append,List.takeWhile_append_dropWhile]

/-- The path ends at the head of a loop. -/
def Leaf.loops (l : Leaf) : Bool := match l.owed with | some (.start ..) | some (.round ..) | some (.bounds ..) => true | _ => false

/-- The calls after which the tables made sense. Loops do not say so. -/
def Leaf.epochs (l : Leaf) : List Nat := if l.loops then [] else (l.past.filter (!·.during.isEmpty)).map (·.id)

theorem Past.came [Hash] {P : Package} {σ : Val} {f : Spec.Flow} {xs : List Sent} (h : Past P σ f xs) :
    (∃ g, Follows f ((xs.dropWhile (·.during.isEmpty)).reverse.map (·.heard σ)) g) ∧
      Stays P.spec f ((xs.dropWhile (·.during.isEmpty)).reverse.map (·.heard σ)) := by
  induction xs with
  | nil => exact ⟨⟨f,.nil f⟩,.nil f⟩
  | cons x xs ih =>
    rw [List.dropWhile_cons]
    split
    · exact ih h.1
    · next some_ =>
      obtain ⟨_,_,g⟩ := h.2.1 (by simpa using some_)
      exact g

/-- As far as the specification came, others have kept to the open methods. -/
theorem Past.stays [Hash] {P : Package} {σ : Val} {f g : Spec.Flow} {xs : List Sent} (h : Past P σ f xs)
    (to : Follows f (xs.reverse.map (·.heard σ)) g) : Stays P.spec f (xs.reverse.map (·.heard σ)) := by
  induction xs generalizing g with
  | nil => exact .nil f
  | cons x xs ih =>
    by_cases some_ : x.during = []
    · rw [List.reverse_cons,List.map_append] at to ⊢
      obtain ⟨m,a,b⟩ := to.split
      refine .append a (ih h.1 a) ?_
      cases b with
      | call _ _ tail => exact ⟨nofun,.nil _⟩
      | window no => exact absurd some_ no
    · exact (h.2.1 some_).2.2.2

theorem Past.known [Hash] {P : Package} {σ : Val} {f : Spec.Flow} {xs : List Sent} (h : Past P σ f xs) :
    ∀ x ∈ xs, x.during ≠ [] →
      Storage.Represents P.layout σ.asked (σ.store x.id) (P.cells (σ.state x.id)) σ.left ∧ Spec.Valid P.spec (σ.state x.id) ∧
        P.Fixed (σ.buf .code) (σ.state x.id) := by
  induction xs with
  | nil => nofun
  | cons x xs ih =>
    intro y m some_
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨(h.2.1 some_).1,(h.2.1 some_).2.1.1.1,(h.2.1 some_).2.1.2⟩
    · exact ih h.1 y m some_

theorem Past.good [Hash] {P : Package} {σ : Val} {f : Spec.Flow} {xs : List Sent} (h : Past P σ f xs) :
    ∀ x ∈ xs, x.during ≠ [] → P.Right (σ.buf .code) (σ.state x.id) := by
  induction xs with
  | nil => nofun
  | cons x xs ih =>
    intro y m some_
    rcases List.mem_cons.mp m with rfl | m
    · exact (h.2.1 some_).2.1
    · exact ih h.1 y m some_

theorem Past.spent [Hash] {P : Package} {σ : Val} {f : Spec.Flow} {xs : List Sent} (h : Past P σ f xs)
    (owes : P.spec.owes ≠ none) : Spent P σ xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨old,_,new⟩ := h
    refine ⟨ih old,?_⟩
    have new := new owes
    split at new
    · next none_ => rw [ite_eq_left none_]; exact new
    · next some_ => rw [ite_eq_right some_]; exact new

/-- A frame that has paid nobody still has all its ether. -/
theorem Spent.calm [Hash] {P : Package} {σ : Val} {xs : List Sent} (h : Spent P σ xs)
    (none_ : ∀ x ∈ xs, x.during = [] ∧ x.value.den σ = 0) : σ.balance 0 ≤ σ.balance (newest xs) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have ⟨shut,free⟩ := none_ x List.mem_cons_self
    have one : σ.balance (newest xs) ≤ σ.balance x.id := by
      have one := h.2
      split at one
      · rwa [free] at one
      · contradiction
    exact Nat.le_trans (ih h.1 fun y m => none_ y (List.mem_cons_of_mem _ m)) one

/-- What a flow keeps is there after some of its calls, if the others keep it too. -/
theorem Follows.holds {V : Spec.State → Prop} {f g : Spec.Flow} {xs : List Heard} (h : Follows f xs g) (e : f.Holds V)
    (known : ∀ x ∈ xs, x.during ≠ [] → V x.state) : g.Holds V := by
  induction h with
  | nil => exact e
  | call _ _ _ ih => exact ih (e _ _) fun x m => known x (List.mem_cons_of_mem _ m)
  | window some_ _ _ _ ih =>
    exact ih (e.2 _ _ (known _ List.mem_cons_self some_)) fun x m => known x (List.mem_cons_of_mem _ m)

/-- The tables at entry, or when call `e` returned. -/
def Val.tables (σ : Val) (s : Spec.State) (e : Nat) : Spec.State := if e = 0 then s else σ.state e

/-- The call that begins at the end of this path is the next request. The tables
that others can see now are those of the specification, and what is left of the ether covers them. -/
def Leaf.Shows (P : Package) [Hash] (l : Leaf) (σ : Val) (f : Spec.Flow) : Prop :=
  match l.state.sent with
  | [] => False
  | x :: xs => ∃ q t k, Follows f (xs.reverse.map (·.heard σ)) (.call q (some ⟨t,x.during⟩) k) ∧
      Carries (x.asks σ) x.gas q ∧ Spec.Valid P.spec t ∧
      Storage.Represents P.layout σ.asked (l.state.writes.over σ (σ.store l.state.epoch)) (P.cells t) σ.left ∧
      P.spec.Backs t (unspent (σ.balance (newest xs)) (x.value.den σ))

/-- The code has looked, and nobody is at the address that the specification calls next. -/
def Leaf.Deserts [Hash] (l : Leaf) (σ : Val) (why : Spec.Failure) (f : Spec.Flow) : Prop :=
  l.looks = true ∧ f.Deserts (fun t => σ.codeSize l.state.outer t = 0) why

/-- `Fulfills` for a path with calls. -/
def Leaf.Obeys (P : Package) [Hash] (l : Leaf) (σ : Val) (s : Spec.State) : Prop :=
  let i := Abi.input P.spec σ.frame.data
  let flow := P.entered σ s
  match l.kind with
  | .fault => (σ.frame.readOnly = true ∧ writes P.spec i = true) ∨
      ∃ n g, Follows flow ((l.heard σ).take n) g ∧ g.Fails .invalid
  -- The failure may be certain already after some of the calls, or because nobody is at the next address.
  | .reverted => ∃ why n g, Follows flow ((l.heard σ).take n) g ∧ (g.Fails why ∨ l.Deserts σ why g) ∧
      .reverted (l.data.den σ) = Abi.exit P.spec why
  | .returned => ∃ r, Follows flow (l.heard σ) (.done r) ∧
      l.data.den σ = Abi.encode (Abi.outputs P.spec i) r.values ∧
      logged σ l.calls ++ l.state.logs.reverse.map (SLog.den σ) =
        r.logs.map (Abi.log P.spec σ.frame.owner.val) ∧
      Storage.Represents P.layout σ.asked (l.state.writes.over σ (σ.store l.state.epoch)) (P.cells r.state) σ.left ∧
      P.spec.Backs r.state (σ.balance (newest l.state.sent))

/-- What is known when a frame finds its way open. -/
structure _root_.Hence.Core.Package.Free (P : Package) (doors : List Nat) (σ : Val) (s : Spec.State) : Prop where
  opens : P.Opens doors σ
  /-- A history that rests reaches only states within the limits. Nothing is claimed for an entry while
  a call of the contract leaves methods open. -/
  limits : (∀ g, P.guard = some g → σ.tstore 0 g = 0) → ∀ l ∈ P.limits, l.Holds s
  tick : P.Ticks σ.base.ledger.state.timestamp.val
  /-- The ether that the contract had before this call covers its tables. -/
  backs : P.spec.Backs s (σ.balance 0 - σ.frame.value)

/-- A way that is open only while the contract rests. -/
theorem _root_.Hence.Core.Package.Free.rests {P : Package} {doors : List Nat} {σ : Val} {s : Spec.State}
    (free : P.Free doors σ s) (only : doors = [0]) : ∀ l ∈ P.limits, l.Holds s :=
  free.limits fun g guard => List.eq_of_mem_singleton (only ▸ free.opens g guard)

/-- The code gives up without data, and it has asked a library before. -/
def Leaf.quits (P : Package) (l : Leaf) : Bool :=
  !P.libraries.isEmpty && !l.state.aids.isEmpty && decide (l.kind = .reverted) && l.data.isEmpty

/-- Such a path does not have to say why it gives up if a library did not answer, or if the answer was empty.
The gas or the depth of the calls is the reason then, or the account of the library had no code. It is never the
arguments, see `Excused` and `Unmet`. -/
def Leaf.Answered (P : Package) (l : Leaf) (σ : Val) : Prop :=
  l.quits P = true → ∀ i ∈ l.state.aids, σ.var i ≠ 0 ∧ (W.size (.reply i)).den σ ≠ 0

/-- What is to be shown about a path of an entry that finds its way open. It may use
what the specifications of certified callees say about their answers. -/
def Leaf.Fine (P : Package) (doors : List Nat) (l : Leaf) : Prop :=
  ∀ [Hash] (σ : Val) (s : Spec.State), l.Assumes P σ s → P.Free doors σ s → l.Answered P σ →
    Past P σ (P.entered σ s) l.state.sent → Sincere P.says (P.entered σ s) (l.heard σ) → l.Obeys P σ s

/-- What is to be shown about a path that ends at the head of a loop or at a call
that leaves methods open. A loop may not rely on what earlier calls left behind. -/
def Leaf.Owes (P : Package) (doors : List Nat) (l : Leaf) (g : Owed) : Prop :=
  ∀ [Hash] (σ : Val) (s : Spec.State), l.Assumes P σ s → P.Free doors σ s →
    match g with
    | .window => Past P σ (P.entered σ s) l.state.sent.tail → l.Shows P σ (P.entered σ s)
    | g => g.holds σ

def Leaf.Proved (P : Package) (doors : List Nat) (l : Leaf) : Prop :=
  match l.owed with | none => l.Fine P doors | some g => l.Owes P doors g

/-- What a certificate says about a path besides its price. -/
def Leaf.Settled (P : Package) (doors : List Nat) (l : Leaf) : Prop :=
  l.Void ∨ match l.owed with
  | none => l.locked P doors = true ∧ (l.held P doors = true ∨ l.Fine P doors)
  | some g => l.free P doors = true ∧ l.Owes P doors g

/-! ### A path without calls -/

variable [H : Hash] {P : Package} {doors : List Nat} {l : Leaf} {σ : Val} {s : Spec.State}

theorem Leaf.answered_none (none_ : P.libraries = []) : l.Answered P σ := by
  unfold Leaf.Answered Leaf.quits; rw [none_]; nofun

theorem Leaf.Fine.good (fine : l.Fine P doors) (none_ : P.guard = none) (own : P.libraries = []) (any : P.limits = []) (owes : P.spec.owes = none)
    (alone : l.state.sent = []) (first : l.state.epoch = 0) (blind : l.looks = false) : l.Good P := by
  intro H σ s h
  have quiet : l.heard σ = [] := by unfold Leaf.heard Leaf.calls; rw [alone]; rfl
  have := fine σ s h ⟨fun g e => by rw [none_] at e; contradiction,fun _ l m => (by rw [any] at m; cases m),h.tick,.free owes _ _⟩ (l.answered_none own) (by rw [alone]; exact trivial)
    (by rw [quiet]; exact .nil _)
  have none_ : l.calls = [] := by unfold Leaf.calls; rw [alone]; rfl
  unfold Leaf.Obeys Package.entered at this
  rw [first] at this
  unfold Leaf.Fulfills
  dsimp only at this ⊢
  cases kind : l.kind <;> rw [kind] at this <;> dsimp only at this ⊢
  · obtain ⟨r,follows,data,logs,state,_⟩ := this
    rw [quiet] at follows
    rw [none_] at logs
    refine ⟨r,?_,data,logs,state⟩
    generalize P.spec.enter s _ _ = f at follows
    generalize e : Spec.Flow.done r = g at follows
    cases follows; rfl
  · obtain ⟨why,n,g,follows,fails,data⟩ := this
    rw [quiet,List.take_nil] at follows
    generalize P.spec.enter s _ _ = f at follows ⊢
    cases follows; exact ⟨why,fails.resolve_right fun h => by rw [h.1] at blind; contradiction,data⟩
  · refine this.imp_right fun ⟨n,g,follows,fails⟩ => ?_
    rw [quiet,List.take_nil] at follows
    generalize P.spec.enter s _ _ = f at follows ⊢
    cases follows; exact fails

end Hence.Core.Exec
