import Hence.Core.Sound.System
import Hence.Core.Sound.Alone
import Hence.Core.Sound.Says
import Hence.Core.Sound.Confined

/-! Our contracts in an open world.

Only our contracts run on the exact machine. All other code is abstract: it is
any finite sequence of steps, and no instruction of it is modelled. A step
changes the world in any way that leaves our accounts alone, calls one of our
contracts, or creates one. So the definitions leave room for CREATE2,
SELFDESTRUCT, precompiled contracts and instructions of later forks in the code
of others.

What is assumed about other code is written in `Drift`, `Enters`, `Starts` and
`Opens`, and nowhere else.

Two ways to create a contract are not described, and nothing is claimed about
the result. The first is the initcode of a package with constructor arguments
that are not well formed. The second is any other initcode, also if it installs
the same runtime. In both cases the new contract is part of the other code.

Limits of what is proved. `Runs.lean` shows that the exact machine produces such
histories, also if other code creates a contract from the initcode of a package.
The exact machine has no CREATE2, SELFDESTRUCT and precompiled contracts. So no
proof in Lean compares the definitions with what these do on a chain. -/
namespace Hence.Core.Open
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

/-! ### What others can do -/

/-- The length of every code is a machine word. -/
def Sized (j : State) : Prop := ∀ a, (j.ledger.code a).length < modulus

/-- Whatever was accessed in a transaction stays warm until its end, or until
    the frame reverts that accessed it. -/
structure Warmer (j k : State) : Prop where
  accounts : ∀ a, j.warm a = true → k.warm a = true
  slots : ∀ a x, j.warmSlot a x = true → k.warmSlot a x = true

/-- An account that has code still has code. -/
def CodeStays (j k : State) : Prop := ∀ a, j.ledger.code a ≠ [] → k.ledger.code a ≠ []

/-- Contracts of ours that exist, with their packages. -/
abbrev Ours := List (Address × Child)

/-- The world, and which accounts in it are ours. -/
structure Chain where
  state : State
  ours : Ours := []

/-- Other code did something, but called none of our contracts. They can only
    have received ether, for example from a SELFDESTRUCT. In a static call not
    even this is possible. -/
structure Drift (static : Bool) (w : Chain) (k : State) : Prop where
  kept : ∀ a C, (a,C) ∈ w.ours → ∃ v, account a k = (account a w.state).credit v ∧
    (static = true → v = 0)
  time : blockTime k = blockTime w.state
  /-- Nobody makes ether within a transaction. -/
  ether : supply k.ledger.balance ≤ supply w.state.ledger.balance
  warm : Warmer w.state k
  /-- Code does not vanish within a transaction. A SELFDESTRUCT removes it at the end. -/
  codes : CodeStays w.state k
  sized : Sized k

/-- Other code calls one of our contracts, with any caller, input, value and
    gas. `k` is the world after the payment. -/
structure Enters (static : Bool) (w : Chain) (C : Child) (f : Frame) (k : State) : Prop where
  ours : (f.owner,C) ∈ w.ours
  code : f.codeAt = f.owner
  static : static = true → f.readOnly = true ∧ f.value = 0
  paid : ∀ a D, (a,D) ∈ w.ours →
    account a k = (account a w.state).credit (if a = f.owner then f.value else 0)
  time : blockTime k = blockTime w.state
  ether : supply k.ledger.balance ≤ supply w.state.ledger.balance
  warm : Warmer w.state k
  codes : CodeStays w.state k
  sized : Sized k
  /-- Value, gas and the length of the input are machine words, and less than
      `2^256` wei exist. -/
  sane : Sane k f

/-- Anybody creates a contract from the initcode of a package, by a
    transaction, CREATE or CREATE2. The gas limit of the order includes the price of a
    creation transaction in all cases. -/
structure Starts (cs : List Child) (static : Bool) (w : Chain) (C : Child) (o : Order) : Prop where
  known : C ∈ cs
  writes : static = false
  drift : Drift static w o.world
  lawful : o.Lawful
  /-- Only for packages that count their ether. The creator pays, and that is none of these contracts: a transaction has
      a sender without code, and other code creates with its own address. What our own code creates is in `Own.adopt`. -/
  payer : ∀ D, (o.sender,D) ∈ w.ours → ¬ D.package.CountsEther

/-- A new transaction begins, in the same or in a later block. Balances may
    have changed in any way, but see `keeps`. -/
structure Opens (cs : List Child) (w : Chain) (k : State) : Prop where
  code : ∀ a C, (a,C) ∈ w.ours → k.ledger.code a = w.state.ledger.code a
  storage : ∀ a C, (a,C) ∈ w.ours → k.ledger.state.current a = w.state.ledger.state.current a
  transient : ∀ a C, (a,C) ∈ w.ours → k.ledger.state.transient a = w.state.ledger.state.transient a ∨
    k.ledger.state.transient a = fun _ => 0
  ether : supply k.ledger.balance < modulus
  sized : Sized k
  /-- Only for packages that declare `clock`. -/
  ticks : ∀ C ∈ cs, C.package.Ticks (blockTime k)
  /-- Only for packages that count their ether. The world `k` is there before the first payment of the transaction.
      Our contracts have not paid for anything since `w`: an account with code is no sender of a transaction, so it pays
      neither its value nor its gas. What arrives without a transaction only adds to a balance. -/
  keeps : ∀ a C, (a,C) ∈ w.ours → C.package.CountsEther → w.state.ledger.balance a ≤ k.ledger.balance a

/-- A first transaction, while there is no contract of ours. -/
theorem Opens.first {j : State} (ether : supply j.ledger.balance < modulus) (sized : Sized j)
    (ticks : ∀ C ∈ cs, C.package.Ticks (blockTime j)) : Opens cs ⟨j,[]⟩ j :=
  ⟨fun _ _ m => absurd m List.not_mem_nil,fun _ _ m => absurd m List.not_mem_nil,fun _ _ m => absurd m List.not_mem_nil,ether,sized,ticks,
    fun _ _ m => absurd m List.not_mem_nil⟩

/-! ### What our contracts did -/

/-- One run of our code from its first to its last instruction. -/
structure Visit where
  contract : Child
  world : State
  /-- Our contracts when it began. -/
  ours : Ours
  frame : Frame
  /-- Its calls and creations, with the results. -/
  talks : List Talk
  /-- False if it left the modelled instructions. Then nothing is known about
      the result. It never happens, see `Deed.Meets`. -/
  exact : Bool
  result : Outcome

inductive Deed where
  | visit (v : Visit)
  /-- Others created a contract of ours, or tried to. -/
  | birth (C : Child) (o : Order) (b : Option Birth)
  /-- One of our contracts executed CREATE with the initcode of a package. -/
  | child (C : Child) (data : Bytes) (value : Nat) (v : Talk)

/-- What the frame logs for the instruction that leads from `p` to `q`. -/
def note (p q : Process) : List Talk :=
  open Classical in
  if Creates p then [⟨p,.created q⟩] else
  match beginCall p with
  | .refused _ => [⟨p,.refused⟩]
  | .answered t b => [⟨p,.answered t b⟩]
  | _ => []

/-- Our code creates a contract from the initcode of a package, with any bytes behind it. An address
    without code never has transient storage in the real machine. -/
structure Adopts (cs : List Child) (p q : Process) (C : Child) (data : Bytes) (value : Nat) : Prop where
  known : C ∈ cs
  creates : Creates p
  makes : (Talk.mk p (.created q)).makes = some (value,C.init ++ data)
  clean : Vacant (account (Talk.mk p (.created q)).fresh p.journal)
  odd : ¬ (Talk.mk p (.created q)).Odd

/-- The answer that the creator gets. -/
def raised (p q : Process) : Spec.Reply :=
  (Talk.mk p (.created q)).reply (.create "" [] [] 0)

/-- Our code cannot go on: an instruction that is not modelled, or foreign code
    that would run for our account. -/
def Lost [Hash] (r : Ours) (p : Process) : Prop :=
  LocalCreate.step p = .unsupported ∨ ∃ t C, LocalCreate.step p = .enter t ∧
    (t.child.owner,C) ∈ r ∧ t.child.codeAt ≠ t.child.owner

/-! ### Histories

`asked` contains everything that our code hashes on the way. Every rule adds to
the log. Nothing is ever removed from it, also if the caller reverts. -/

open Classical in
/-- The world after a call in `w`. A failed one has no effect. -/
noncomputable def settle (w : Chain) (r : Ours) (a : Outcome) : Chain :=
  if a.exit.success = true then ⟨a.pending,r⟩ else w

/-- The world after a creation. -/
def founded (o : Order) (C : Child) (r : Ours) : Option Birth → Chain
  | some (.created k) => ⟨k,(o.me,C) :: r⟩
  | _ => ⟨o.world,r⟩

section
variable [H : Hash] (cs : List Child) (asked : List Bytes)

mutual

/-- Our code runs from `p` to its end. `entry` is the world it was entered in. -/
inductive Own : State → Ours → Process → List Deed → List Talk → Bool → Outcome → Ours → Prop
  | halt {entry : State} {r : Ours} {p : Process} {e : Exit} {left : Nat} (act : LocalCreate.step p = .halt e left) :
      Own entry r p [] [] true (close entry p e left) r
  /-- Then anything can happen. -/
  | lost {entry : State} {r s : Ours} {p : Process} (act : Lost r p) (a : Outcome) : Own entry r p [] [] false a s
  | next {entry : State} {r s : Ours} {p q : Process} {l : List Deed} {vs : List Talk} {x : Bool} {a : Outcome}
      (act : LocalCreate.step p = .next q) (asks : ∀ b ∈ (moveCreate p).asked H, b ∈ asked)
      (rest : Own entry r q l vs x a s) : Own entry r p l (note p q ++ vs) x a s
  /-- The same for a creation of one of our contracts. -/
  | adopt {entry : State} {r s : Ours} {p q : Process} {l : List Deed} {vs : List Talk} {x : Bool} {a : Outcome}
      {C : Child} {data : Bytes} {value : Nat} (ours : Adopts cs p q C data value)
      (act : LocalCreate.step p = .next q) (asks : ∀ b ∈ (moveCreate p).asked H, b ∈ asked)
      (rest : Own entry (if (raised p q).Fails then r else ((Talk.mk p (.created q)).fresh,C) :: r)
        q l vs x a s) :
      Own entry r p (.child C data value ⟨p,.created q⟩ :: l) (note p q ++ vs) x a s
  | call {entry : State} {r r' s : Ours} {p : Process} {t : Call} {b a : Outcome} {l l' : List Deed} {vs : List Talk}
      {x : Bool} (act : LocalCreate.step p = .enter t) (child : Called r t.entry t.child l b r')
      (rest : Own entry (settle ⟨t.entry,r⟩ r' b).ours (resume t b) l' vs x a s) :
      Own entry r p (l ++ l') (⟨p,.called t b⟩ :: vs) x a s

/-- A call that one of our contracts makes, or a call of one of them. -/
inductive Called : Ours → State → Frame → List Deed → Outcome → Ours → Prop
  | ours {r s : Ours} {j : State} {f : Frame} {l : List Deed} {vs : List Talk} {x : Bool}
      {a : Outcome} {C : Child} (mem : (f.owner,C) ∈ r) (code : f.codeAt = f.owner)
      (run : Own j r (start j f) l vs x a s) :
      Called r j f (l ++ [.visit ⟨C,j,r,f,vs,x,a⟩]) a s
  /-- Other code answers what it likes. It cannot return more gas than it got. -/
  | others {r : Ours} {j : State} {f : Frame} {l : List Deed} {w : Chain} {a : Outcome}
      (out : ∀ C, (f.owner,C) ∉ r) (steps : Steps f.readOnly ⟨j,r⟩ l w)
      (post : a.pending = if a.exit.success = true then w.state else j)
      (gas : a.gasLeft ≤ f.gas) (size : (data a.exit).length < 2^64) : Called r j f l a w.ours

/-- Other code runs, within one transaction. -/
inductive Steps : Bool → Chain → List Deed → Chain → Prop
  | done {static : Bool} (w : Chain) : Steps static w [] w
  | drift {static : Bool} {w v : Chain} {k : State} {l : List Deed} (step : Drift static w k)
      (rest : Steps static ⟨k,w.ours⟩ l v) : Steps static w l v
  | enter {static : Bool} {w v : Chain} {k : State} {C : Child} {f : Frame} {l l' : List Deed}
      {a : Outcome} {s : Ours} (step : Enters static w C f k) (call : Called w.ours k f l a s)
      (rest : Steps static (settle w s a) l' v) : Steps static w (l ++ l') v
  | create {static : Bool} {w v : Chain} {C : Child} {o : Order} {l : List Deed}
      (step : Starts cs static w C o)
      (asks : ∀ b ∈ (birthGame o (C.package.initcode C.init o)).asked H, b ∈ asked)
      (rest : Steps static (founded o C w.ours (birth o (C.package.initcode C.init o))) l v) :
      Steps static w (.birth C o (birth o (C.package.initcode C.init o)) :: l) v
  /-- A frame of other code reverted. Our contracts had seen its calls. -/
  | undone {static : Bool} {w v u : Chain} {l l' : List Deed} (lost : Steps static w l u)
      (rest : Steps static w l' v) : Steps static w (l ++ l') v

end

/-- Any number of transactions. -/
inductive History : Chain → List Deed → Chain → Prop
  | done (w : Chain) : History w [] w
  | next {w v u : Chain} {k : State} {l l' : List Deed} (opens : Opens cs w k)
      (steps : Steps cs asked false ⟨k,w.ours⟩ l v) (rest : History v l' u) : History w (l ++ l') u

end

/-! ### What is guaranteed -/

/-- The states that the specification alone allows from the creation on. -/
inductive Reached (P : Package) (me : Address) : Spec.State → Prop
  | born {now : Nat} {c : Spec.Ctx} {args : List Nat} {r : Spec.Outcome} (real : Genuine me now c)
      (typed : Spec.accepts P.spec.creation.inputs args = true)
      (flow : (P.spec.create c args).Permits [] (.success r)) : Reached P me r.state
  | later {now : Nat} {s t : Spec.State} (past : Reached P me s) (moves : P.Moves me now none s t) :
      Reached P me t
  /-- A contract without a lock can be entered during its own calls. It is then in the state that the
      specification shows at this call. A contract with a lock never looks idle meanwhile. -/
  | during {now : Nat} {s t : Spec.State} {c : Spec.Ctx} {i : Spec.Input} (past : Reached P me s) (free : P.guard = none)
      (real : Genuine me now c) (shown : P.AtCall me now (P.turn none s c i) t) : Reached P me t

/-- Any number of transactions lead from `s` to `t`. -/
inductive Onward (P : Package) (me : Address) (s : Spec.State) : Spec.State → Prop
  | refl : Onward P me s s
  | later {now : Nat} {t u : Spec.State} (past : Onward P me s t) (moves : P.Moves me now none t u) : Onward P me s u
  /-- A contract without a lock can be entered during its own calls, as in `Reached.during`. -/
  | during {now : Nat} {t u : Spec.State} {c : Spec.Ctx} {i : Spec.Input} (past : Onward P me s t) (free : P.guard = none)
      (real : Genuine me now c) (shown : P.AtCall me now (P.turn none t c i) u) : Onward P me s u

/-- Where a contract comes from. Either the history creates it, or it is there when the history begins, in one of these
states. -/
abbrev Origin := Option (Spec.State → Prop)

/-- The states that the specification alone allows for a contract of this origin. -/
def Since (P : Package) (me : Address) : Origin → Spec.State → Prop
  | none, s => Reached P me s
  | some S, s => ∃ t, S t ∧ Onward P me t s

abbrev Origins := Address → Child → Origin

/-- Every contract is created in the history. -/
def Origins.none : Origins := fun _ _ => Option.none

/-- A world in which a history may begin. Each contract of ours that is there rests, in a state that `F` names. If this is
false for the real contract, then the guarantee says nothing about it. So a report has to say of each part how it is known.

`before` has everything that was hashed for the entries of these states. No other hash of the past matters, see
`Package.At.wider`. -/
structure Standing [Hash] (cs : List Child) (F : Origins) (before : List Bytes) (w : Chain) : Prop where
  known : ∀ a C, (a,C) ∈ w.ours → C ∈ cs
  one : ∀ a C D, (a,C) ∈ w.ours → (a,D) ∈ w.ours → C = D
  native : ∀ a C, (a,C) ∈ w.ours → precompile a = false
  /-- The account has the code of the package, with the fields of this state that stand in the code, its storage holds this
      state and nothing else, the state is valid, and nobody is inside the contract. -/
  rests : ∀ a C, (a,C) ∈ w.ours → ∃ S s, F a C = some S ∧ S s ∧ C.package.At before (account a w.state) (.idle s)
  /-- `F` names no contract that is not there. -/
  there : ∀ a C, F a C ≠ none → (a,C) ∈ w.ours
  /-- A package can have limits that every history keeps from the creation on, although no invariant states them. Here
      they have to hold from this state on. `Onward.limits` says what is enough for that. -/
  limits : ∀ a C S, F a C = some S → ∀ s, S s → ∀ t, Onward C.package a s t → ∀ l ∈ C.package.limits, l.Holds t

/-- A world without a contract of ours is a beginning for every family. -/
theorem Standing.empty [Hash] {cs : List Child} {before : List Bytes} (j : State) : Standing cs .none before ⟨j,[]⟩ :=
  ⟨fun _ _ m => absurd m List.not_mem_nil,fun _ _ _ m => absurd m List.not_mem_nil,fun _ _ m => absurd m List.not_mem_nil,
    fun _ _ m => absurd m List.not_mem_nil,fun _ _ h => absurd rfl h,fun _ _ _ h => nomatch h⟩

/-- The contract was in a phase it can be in before it got the payment, and did what the specification
    says for this phase. -/
structure Visit.Meets [Hash] (asked : List Bytes) (v : Visit) (F : Origins := .none) : Prop where
  exact : v.exact = true
  phase : ∃ φ, v.contract.package.At asked (prior v.frame.owner v.world v.frame) φ ∧
    ∀ s, φ = .idle s → Since v.contract.package v.frame.owner (F v.frame.owner v.contract) s
  acts : ∀ φ, v.contract.package.At asked (prior v.frame.owner v.world v.frame) φ →
    ∃ ψ, v.contract.package.Acts asked v.world v.frame φ v.talks v.result ψ ∧
      v.contract.package.At asked (account v.frame.owner v.result.pending) ψ
  /-- Nobody whom it called was short of gas because of it. Otherwise a contract could make each call fail
      and then give that as its reason. `acts` says the same about its libraries. -/
  fed : Fed v.frame.gas (v.contract.package.claim v.frame.data) v.contract.package.spec.caps (v.contract.package.foreign v.talks)

def Deed.Meets [Hash] (asked : List Bytes) (d : Deed) (F : Origins := .none) : Prop :=
  match d with
  | .visit v => v.Meets asked F
  | .birth C o r => ∃ b, r = some b ∧ C.package.Begins C.init asked C.need o b ∧
      ((C.package.initcode C.init o).length ≤ 49152 → o.intrinsic (C.package.initcode C.init o) + C.need ≤ o.gas → C.package.Settles C.init asked o b)
  | .child C data value v => C.package.Raised asked C.need data value v (v.reply (.create "" [] [] 0)) ∧
      -- the new contract gets `value` from its creator, and nothing else in the world changes
      v.Leaves value (v.reply (.create "" [] [] 0))

/-- A set of contracts, each with its address. -/
abbrev Group := Address → Child → Prop

/-- A request for the callee `n` of `P` goes to a contract of the group that was created from the
    package with this name. Equal code is not enough: other initcode can install it in another state.
    An answer about which `P` assumes something obeys this assumption. -/
def _root_.Hence.Core.Package.bound (P : Package) (G : Group) (r : Ours) : Says
  | .call to _ _ _ (.certified n), _ => ∀ p, P.peers.lookup n = some p →
      ∃ a D, a.val = to ∧ (a,D) ∈ r ∧ G a D ∧ D.name = n
  | .call _ _ _ args (.assumed n law), .returned vs => n ∈ P.laws → Spec.lawful law args vs = true
  | _, _ => True

/-- All requests and answers of this visit are like this. Its libraries were there, or their accounts were empty. -/
def Visit.Bound [Hash] (asked : List Bytes) (G : Group) (v : Visit) : Prop :=
  (∀ φ, v.contract.package.At asked (prior v.frame.owner v.world v.frame) φ →
    v.contract.package.Honest asked v.frame.owner (v.contract.package.bound G v.ours)
      (v.contract.package.flow (ctx v.world v.frame) (Abi.input v.contract.package.spec v.frame.data) φ)
      (v.contract.package.foreign v.talks)) ∧
  v.contract.package.Served v.talks

/-- The contracts of the group find all their callees in the group. This is a condition on who
    deploys and configures them. The group got only answers that obey its assumptions. Whenever it
    asked a library, that account had the code of the library or none, up to the end of this log. A contract without certified callees,
    assumptions and libraries always fulfils all of it.

    One answer that breaks an assumption takes the contract out of every closed group for the rest of
    the history. The history before that transaction has a log of its own, so its claims stay. -/
def Closed [Hash] (asked : List Bytes) (log : List Deed) (G : Group) : Prop :=
  ∀ v, .visit v ∈ log → G v.frame.owner v.contract → v.Bound asked G

/-- The specifications explain all creations. For every closed group they explain what its contracts
    did and in which state they are now, whatever happened to contracts outside of the group. `F` says which
    of them were there when the history began, and in which states. -/
structure Explained [Hash] (asked : List Bytes) (log : List Deed) (w : Chain) (F : Origins := .none) : Prop where
  births : ∀ d ∈ log, (∀ v, d ≠ .visit v) → d.Meets asked F
  visits : ∀ G, Closed asked log G → ∀ v, .visit v ∈ log → G v.frame.owner v.contract → v.Meets asked F
  now : ∀ G, Closed asked log G → ∀ a C, (a,C) ∈ w.ours → G a C → ∃ s, Since C.package a (F a C) s ∧
    C.package.At asked (account a w.state) (.idle s)

/-! ### The adversary

It is everybody except our contracts: deployers, users, miners and all other
code. It sees the whole world, remembers everything and hashes when it wants.
One query pays for one hash, no matter where it is computed. -/

inductive Move (cs : List Child) (static : Bool) (w : Chain) where
  | drift (k : State) (ok : Drift static w k)
  | enter (C : Child) (f : Frame) (k : State) (ok : Enters static w C f k)
  | create (C : Child) (o : Order) (ok : Starts cs static w C o)
  /-- All moves up to the matching `leave` will be undone. -/
  | attempt
  | leave (exit : Exit) (left : Nat)

/-- What it learns. It always sees the whole world as well. -/
inductive News where
  /-- A call by one of our contracts starts other code. -/
  | called (f : Frame)
  /-- What it did has gone into the log. -/
  | done (d : Deed)
  | undone

end Hence.Core.Open

/-- The result and the number of questions. -/
def Hence.Core.Storage.Game.counted {α : Type u} : Storage.Game α → Storage.Game (α × Nat)
  | .done a => .done (a,0)
  | .ask p next => .ask p fun v => (next v).counted.bind fun (a,n) => .done (a,n+1)

namespace Hence.Core.Open
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

structure Adversary (cs : List Child) where
  Memory : Type
  first : Memory
  /-- The world in which the next transaction starts, or the end. -/
  opens : Memory → (w : Chain) → Game (Memory × Option {k : State // Opens cs w k})
  next : Memory → (static : Bool) → (w : Chain) → Game (Memory × Move cs static w)
  hears : Memory → News → Memory

namespace Adversary
variable {cs : List Child} (A : Adversary cs)

/-- What has happened in one part of the game. -/
structure Part where
  memory : A.Memory
  ours : Ours
  log : List Deed := []
  /-- The hashes that the adversary computed. -/
  queries : Nat := 0

/-- One frame of our code. -/
structure Run extends A.Part where
  talks : List Talk := []
  exact : Bool := true
  result : Outcome

/-- Other code, until it leaves. -/
structure Turn extends A.Part where
  state : State
  exit : Exit := .exception
  left : Nat := 0

variable {A}

/-- `y` happened after something else. -/
def Run.after (y : A.Run) (vs : List Talk) (log : List Deed) (queries : Nat := 0) : A.Run :=
  {y with log := log ++ y.log, queries := queries + y.queries, talks := vs ++ y.talks}

def Turn.after (y : A.Turn) (log : List Deed) (queries : Nat) : A.Turn :=
  {y with log := log ++ y.log, queries := queries + y.queries}

variable (A)

/-- Our code has left the modelled instructions. -/
def lost (m : A.Memory) (entry : State) (r : Ours) : A.Run :=
  {memory := m, ours := r, exact := false, result := ⟨entry,.exception,0,[]⟩}

open Classical in
/-- Our code. The machine decides everything here, except the answers of other
    code. The number bounds the instructions. One more than the gas is enough. -/
noncomputable def own (others : A.Memory → Bool → Chain → Game A.Turn) :
    Nat → A.Memory → State → Ours → Process → Game A.Run
  | 0, m, entry, r, _ => .done (A.lost m entry r)
  | n+1, m, entry, r, p => (moveCreate p).bind fun
    | .unsupported => .done (A.lost m entry r)
    | .halt e left => .done {memory := m, ours := r, result := close entry p e left}
    | .next q =>
      if h : ∃ x : Child × Bytes × Nat, Adopts cs p q x.1 x.2.1 x.2.2 then
        let x := h.choose
        (own others n m entry (if (raised p q).Fails then r else
          ((Talk.mk p (.created q)).fresh,x.1) :: r) q).bind fun y =>
        .done (y.after (note p q) [.child x.1 x.2.1 x.2.2 ⟨p,.created q⟩])
      else (own others n m entry r q).bind fun y => .done (y.after (note p q) [])
    | .enter t =>
      if h : ∃ C, (t.child.owner,C) ∈ r then
        if t.child.codeAt ≠ t.child.owner then .done (A.lost m entry r) else
        (own others n m t.entry r (start t.entry t.child)).bind fun b =>
        (own others n b.memory entry (settle ⟨t.entry,r⟩ b.ours b.result).ours (resume t b.result)).bind fun y =>
        .done (y.after [⟨p,.called t b.result⟩]
          (b.log ++ [.visit ⟨h.choose,t.entry,r,t.child,b.talks,b.exact,b.result⟩]) b.queries)
      else
        (others (A.hears m (.called t.child)) t.child.readOnly ⟨t.entry,r⟩).bind fun b =>
        let exit := if (data b.exit).length < 2^64 then b.exit else .exception
        let a : Outcome := ⟨if exit.success = true then b.state else t.entry,exit,min b.left t.child.gas,[]⟩
        (own others n b.memory entry (settle ⟨t.entry,r⟩ b.ours a).ours (resume t a)).bind fun y =>
        .done (y.after [⟨p,.called t a⟩] b.log b.queries)

/-- Other code. The number bounds the moves. When it is used up, the code
    leaves. Every finite behaviour fits a large enough number. -/
noncomputable def others : Nat → A.Memory → Bool → Chain → Game A.Turn
  | 0, m, _, w => .done {memory := m, ours := w.ours, state := w.state}
  | n+1, m, static, w => (A.next m static w).counted.bind fun ((m,move),q) => match move with
    | .leave exit left => .done {memory := m, ours := w.ours, state := w.state, exit, left, queries := q}
    | .drift k _ => (others n m static ⟨k,w.ours⟩).bind fun y => .done (y.after [] q)
    | .enter C f k _ =>
      (A.own (others n) (f.gas+1) m k w.ours (start k f)).bind fun b =>
      let d := Deed.visit ⟨C,k,w.ours,f,b.talks,b.exact,b.result⟩
      (others n (A.hears b.memory (.done d)) static (settle w b.ours b.result)).bind fun y =>
      .done (y.after (b.log ++ [d]) (q + b.queries))
    | .create C o _ => (birthGame o (C.package.initcode C.init o)).bind fun b =>
      (others n (A.hears m (.done (.birth C o b))) static (founded o C w.ours b)).bind fun y =>
      .done (y.after [.birth C o b] q)
    | .attempt => (others n m static w).bind fun b =>
      (others n (A.hears b.memory .undone) static w).bind fun y => .done (y.after b.log (q + b.queries))

/-- `turns` transactions. No code makes more than `moves` moves in one frame. -/
noncomputable def play (moves : Nat) : Nat → A.Memory → Chain → Game A.Turn
  | 0, m, w => .done {memory := m, ours := w.ours, state := w.state}
  | n+1, m, w => (A.opens m w).counted.bind fun ((m,k),q) => match k with
    | none => .done {memory := m, ours := w.ours, state := w.state, queries := q}
    | some k => (A.others moves m false ⟨k,w.ours⟩).bind fun b =>
      (play moves n b.memory ⟨b.state,b.ours⟩).bind fun y => .done (y.after b.log (q + b.queries))

/-- The beginning is the first move. It may ask for hashes, since the storage of a contract that is there already was
    written with them, and these questions count like all others. In the usual beginning none of our contracts exists. The
    first transaction starts in any world. -/
noncomputable def game (moves turns : Nat) (start : Game Chain := .done ⟨{ledger := {state := {}}},[]⟩) : Game A.Turn :=
  start.counted.bind fun (w,q) => (A.play moves turns A.first w).bind fun y => .done (y.after [] q)

end Adversary

/-- The gas of the frames that a talk entered. A constructor is not a frame. -/
def handed (v : Talk) : Nat :=
  match v.result with
  | .called .. => v.used
  | _ => 0

/-- The gas that our code burned, without the frames it called. The call itself
    costs at least 100. The creator pays for a child. -/
def Deed.gas : Deed → Nat
  | .visit v => 100 + (v.frame.gas - v.result.gasLeft - (v.talks.map handed).sum)
  | .birth _ o _ => o.gas
  | .child .. => 0

/-! ### Certificates

`Path`, `Fair`, `Entry` and `Frames` are what the symbolic executor proves about
the bytes of a contract. They mention neither other code nor histories. -/

/-- The path of one frame, given all answers. Who computed them does not matter. -/
inductive Path [H : Hash] (asked : List Bytes) : Process → List Talk → Process → Prop
  | here (p : Process) : Path asked p [] p
  | next {p q r : Process} {vs : List Talk} (act : LocalCreate.step p = .next q)
      (asks : ∀ b ∈ (moveCreate p).asked H, b ∈ asked) (rest : Path asked q vs r) :
      Path asked p (note p q ++ vs) r
  | call {p r : Process} {t : Call} {b : Outcome} {vs : List Talk} (act : LocalCreate.step p = .enter t)
      (rest : Path asked (resume t b) vs r) : Path asked p (⟨p,.called t b⟩ :: vs) r

/-- What our code may expect from a call, whoever is called. -/
structure Fair (me : Address) (R : Rules) (t : Call) (b : Outcome) : Prop where
  gas : b.gasLeft ≤ t.child.gas
  /-- The callee has paid for this memory. -/
  size : (data b.exit).length < 2^64
  ether : supply b.pending.ledger.balance ≤ supply t.entry.ledger.balance
  warm : Warmer t.entry b.pending
  codes : CodeStays t.entry b.pending
  sized : Sized b.pending
  keeps : R.Inv (prior me t.entry t.child) → R.Inv (account me b.pending) ∧
    R.Rel (prior me t.entry t.child) (account me b.pending)
  static : t.child.readOnly = true → account me b.pending = account me t.entry

def Fairly (me : Address) (R : Rules) (vs : List Talk) : Prop :=
  ∀ v ∈ vs, ∀ t b, v.result = .called t b → Fair me R t b

/-- If the contract rests, its storage holds a state that the specification reaches, from the creation or from a state
    after which the limits hold. -/
def Past (P : Package) [Hash] (asked : List Bytes) (me : Address) (x : Account) : Prop :=
  ∃ o : Origin, (∀ S, o = some S → ∀ s, S s → ∀ t, Onward P me s t → ∀ l ∈ P.limits, l.Holds t) ∧
    ∀ s, P.At asked x (.idle s) → ∃ t, Since P me o t ∧ P.At asked x (.idle t)

/-- One entry of an own frame. -/
structure Entry (P : Package) [H : Hash] (asked : List Bytes) (me : Address) (j : State) (f : Frame)
    (φ : Phase) : Prop where
  own : Sound.Own me f
  /-- The account has what the frame was paid. -/
  funds : f.value ≤ j.ledger.balance me
  native : precompile me = false
  sane : Sane j f
  sized : Sized j
  tick : P.Ticks (blockTime j)
  at_ : P.At asked (prior me j f) φ
  safe : ¬ Collides H P.layout.risk asked
  past : Past P asked me (prior me j f)

/-- The certificate of the runtime, proved from its bytes. What the package says about the answers of
    certified and assumed callees is a premise of `acts`, and of nothing else. That the libraries were
    there is a premise everywhere. -/
structure Frames (P : Package) : Prop where
  acts : ∀ [Hash] {asked me j f φ vs p e left}, Entry P asked me j f φ → Path asked (start j f) vs p →
    Fairly me (P.rules asked me) vs → P.Served vs →
    P.Honest asked me P.says (P.flow (ctx j f) (Abi.input P.spec f.data) φ) (P.foreign vs) →
    LocalCreate.step p = .halt e left →
    ∃ ψ, P.Acts asked j f φ vs (close j p e left) ψ ∧ P.At asked (account me (close j p e left).pending) ψ
  /-- Every call is made in a phase, and never runs other code for the account.
      If the contract looks idle meanwhile, its state is the one it was entered
      in, or it has no lock and the specification shows this state at the call. Without this the theorem would be false (an argument on paper, Lean has
      not checked it): when gas is low, the code could write a state that the
      specification never reaches, call somebody without a lock, and fail.
      `acts` allows that, but whoever enters during the call sees this state. -/
  calls : ∀ [Hash] {asked me j f φ vs p t}, Entry P asked me j f φ → Path asked (start j f) vs p →
    Fairly me (P.rules asked me) vs → P.Served vs → LocalCreate.step p = .enter t →
    Routed me t.entry t.child ∧ ∃ χ, P.At asked (prior me t.entry t.child) χ ∧ ∀ s, χ = .idle s → φ = .idle s ∨
      P.guard = none ∧ ∃ u, φ = .idle u ∧ P.AtCall me (blockTime j) (P.turn none u (ctx j f) (Abi.input P.spec f.data)) s
  /-- No instruction outside the machine is ever reached. -/
  known : ∀ [Hash] {asked me j f φ vs p}, Entry P asked me j f φ → Path asked (start j f) vs p →
    Fairly me (P.rules asked me) vs → P.Served vs → LocalCreate.step p ≠ .unsupported
  /-- Every call gets the gas that the frame itself does not need. -/
  feeds : ∀ [Hash] {asked me j f φ vs p}, Entry P asked me j f φ → Path asked (start j f) vs p →
    Fairly me (P.rules asked me) vs → P.Served vs → Fed f.gas (P.claim f.data) P.spec.caps (P.foreign vs)

/-- The storage says everything about the state. `Package.At` ties a state to the storage by `Represents` and `Valid`.
    A field that stands in the code is tied to it by `Fixed`.
    If two states are tied to the same storage and code like this, every field has the same value in both, for all keys that are
    words of their types. So no field is missing in what the theorem says about the storage. A field without a slot of
    its own follows from the others by an invariant. -/
def _root_.Hence.Core.Package.Determined (P : Package) : Prop :=
  ∀ [Hash] {asked : List Bytes} {storage left : Nat → Nat} {code : Bytes} {s t : Spec.State},
    Represents P.layout asked storage (P.cells s) left → P.Fixed code s → Spec.Valid P.spec s →
    Represents P.layout asked storage (P.cells t) left → P.Fixed code t → Spec.Valid P.spec t →
    ∀ T ∈ P.spec.tables, ∀ ks, Spec.keysFit (T.keys.map Spec.Ty.key) ks → s T.name ks = t T.name ks

/-- So the sum over a table is a function of the storage too: it has the same value in two states that are tied to the same
    storage. It counts one entry for each object, that is for each list of keys that fit the types of the table. -/
theorem _root_.Hence.Core.Package.Determined.sum {P : Package} (d : P.Determined) (formed : P.spec.formed = true) [Hash]
    {asked : List Bytes} {storage left : Nat → Nat} {code : Bytes} {s t : Spec.State}
    (a : Represents P.layout asked storage (P.cells s) left) (fs : P.Fixed code s) (hs : Spec.Valid P.spec s)
    (b : Represents P.layout asked storage (P.cells t) left) (ft : P.Fixed code t) (ht : Spec.Valid P.spec t)
    {T : Spec.Table} (mem : T ∈ P.spec.tables) {n : Nat} (h : Spec.Total s T.name T.keys n) : Spec.Total t T.name T.keys n :=
  h.adds.congr fun k fit => d b ft ht a fs hs T mem k (by rwa [Spec.keys_words (Spec.formed_keys formed mem)])

/-- The storage of every member of the family decides what counts as a collision. -/
def risk (cs : List Child) : Risk := cs.foldr (fun C r => C.package.layout.risk.join r) {}

/-- Everything that is computed for a family of contracts. A single contract is
    a family of one. -/
structure Certificate (cs : List Child) : Prop where
  names : (cs.map (·.name)).Nodup
  runtime : ∀ C ∈ cs, Frames C.package
  creation : ∀ C ∈ cs, C.package.Constructor C.init C.need
  alone : ∀ C ∈ cs, C.package.Alone C.init
  affordable : ∀ C ∈ cs, C.package.Affordable C.init C.need
  endowed : ∀ C ∈ cs, C.package.Endowed C.init C.need cs
  wire : ∀ C ∈ cs, Abi.static C.package.spec = true
  code : ∀ C ∈ cs, C.package.runtime ≠ []
  /-- No two entries of a storage have the same slot, if their hashes do not collide. -/
  formed : ∀ C ∈ cs, C.package.layout.WellFormed
  /-- Whatever they create belongs to the family. -/
  children : ∀ C ∈ cs, ∀ x ∈ C.package.children, ∃ D ∈ cs, (D.name,D.init) = x
  /-- Every callee that a proof relies on belongs to the family, with this specification. -/
  peers : ∀ C ∈ cs, ∀ x ∈ C.package.peers, ∃ D ∈ cs, D.name = x.1 ∧ D.package.spec = x.2
  /-- With a wrong callee or a wrong answer a contract can leave its states, but not the modelled
      instructions. -/
  contained : ∀ C ∈ cs, C.package.Unaided ∨ C.package.contained = true
  determined : ∀ C ∈ cs, C.package.Determined
  confined : ∀ C ∈ cs, C.package.Confined
  /-- The inputs whose keccak the code holds are apart under keccak. -/
  clean : (risk cs).Clean

/-- The meaning of a certificate. -/
structure Guarantee (cs : List Child) : Prop where
  affordable : ∀ C ∈ cs, C.package.Affordable C.init C.need
  endowed : ∀ C ∈ cs, C.package.Endowed C.init C.need cs
  wire : ∀ C ∈ cs, Abi.static C.package.spec = true
  usual : ∀ C ∈ cs, C.package.Usual
  children : ∀ C ∈ cs, ∀ x ∈ C.package.children, ∃ D ∈ cs, (D.name,D.init) = x
  peers : ∀ C ∈ cs, ∀ x ∈ C.package.peers, ∃ D ∈ cs, D.name = x.1 ∧ D.package.spec = x.2
  /-- No field is missing in the states that `exact` speaks about. -/
  determined : ∀ C ∈ cs, C.package.Determined
  /-- No storage changes but that of the entries that the specification changes. See `Visit.Spares` for one call. -/
  confined : ∀ C ∈ cs, C.package.Confined
  /-- Every history is explained, if no two of the hashed inputs collide. It may begin in any world `v` in which each of our
      contracts that is there rests in a state of `F`. If none is there, this is no condition, see `Standing.empty`.
      The claim holds at the end of each transaction. A callee that is replaced later changes nothing about the time before. -/
  exact : ∀ [H : Hash] (asked before : List Bytes) (F : Origins) (v : Chain) (log : List Deed) (w : Chain),
    Standing cs F before v → (∀ b ∈ before, b ∈ asked) →
    History cs asked v log w → ¬ Collides H (risk cs) asked → Explained asked log w F
  /-- For a random hash, an adversary with `queries` hashes that makes our
      contracts burn `gas` gas almost never sees anything else. The hashes that `start` needs count among the `queries`.
      Two entries whose hashes collide cannot both be stored, so for such a hash `start` may be anything. Whoever prepared
      the start has seen the hash, so the states `F` that it may hold depend on it too. The code holds the keccak of the
      named inputs, so these lie outside of the random part, and there the hash is keccak. -/
  likely : ∀ (A : Adversary cs) (moves turns queries gas : Nat) (F : Hash → Origins) (start : Game Chain),
    (∀ H : Hash, ¬ Collides H (risk cs) (start.asked H) → Standing cs (F H) (start.asked H) (start.eval H)) →
    (∀ H, ((A.game moves turns start).eval H).queries ≤ queries) →
    (∀ H, (((A.game moves turns start).eval H).log.map Deed.gas).sum ≤ gas) →
    ∀ {domain : List Bytes}, domain.Nodup →
    (∀ H, ∀ p ∈ (A.game moves turns start).asked H, p ∈ (risk cs).named ∨ p ∈ domain) → (∀ p ∈ (risk cs).named, p ∉ domain) →
    ∀ H, (∀ p ∈ (risk cs).named, H.word p = EVM.keccak p) → Pr domain H (fun K =>
        let end_ := (A.game moves turns start).eval K
        ¬ @Explained K ((A.game moves turns start).asked K) end_.log ⟨end_.state,end_.ours⟩ (F K)) ≤
      (((risk cs).cost (queries + gas/30) : Nat) : Rat) / (2^256 : Nat)

/-- The history of contracts that are all created in it. -/
theorem Guarantee.created {cs : List Child} (h : Guarantee cs) [H : Hash] (asked : List Bytes) (j : State) (log : List Deed)
    (w : Chain) (past : History cs asked ⟨j,[]⟩ log w) (safe : ¬ Collides H (risk cs) asked) : Explained asked log w :=
  h.exact asked [] .none _ log w (.empty j) (fun _ m => absurd m List.not_mem_nil) past safe

/-- `whole` in `Likely.lean` proves it. -/
def Theorem : Prop := ∀ cs, Certificate cs → Guarantee cs

end Hence.Core.Open
