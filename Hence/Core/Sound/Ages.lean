import Hence.Core.Sound.Package

/-! A contract in stages in an open world.

A contract that can be upgraded goes through stages, for example before and
after the upgrade. Its code calls nobody, except the code of the next version.
So all code of others runs between two entries into the contract, and here it is
abstract as in `Open.lean`. No instruction of it is modelled, and nothing is said
about it but that it leaves our account alone. A frame of others can also revert
after it has called the contract. Then the entries below it are undone, but they
have to follow the specification too.

There is one exception. The authority can name code that nobody has checked. Our
account runs this code, so nothing can be claimed after that. If the code leaves
the machine, the history ends there. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Execution Storage Sound

/-- The stages of a contract and what may happen in them. -/
structure Course (Stage : Type) where
  At : State → Stage → Prop
  /-- How one entry in a block of this time changes the stage. -/
  Later : Nat → Stage → Stage → Prop
  /-- What one entry does. -/
  Does : State → Frame → Outcome → Stage → Stage → Prop
  /-- The only reason for an entry whose code leaves the machine. -/
  Waits : State → Frame → Stage → Prop

/-- What the certificate has to supply. -/
structure Course.Holds {Stage : Type} (K : Course Stage) (me : Address) [Hash] (asked : List Bytes) : Prop where
  frame : ∀ {j f a s}, Own me f → Sane j f → f.value ≤ j.ledger.balance me → (∀ x ∈ hashed j (start j f), x ∈ asked) → run j f = some a → K.At j s →
    ∃ t, K.At a.pending t ∧ K.Later (blockTime j) s t ∧ K.Does j f a s t
  waits : ∀ {j f s}, Own me f → Sane j f → f.value ≤ j.ledger.balance me → (∀ x ∈ hashed j (start j f), x ∈ asked) → K.At j s → run j f = none → K.Waits j f s

/-! ### Histories -/

/-- One entry into the contract, by a transaction or by a call of other code. `world` is what the entry finds, with
    the payment. The result is what the machine computes. -/
abbrev Entrance := Transaction

namespace Entrance

/-- The hashes are computed one after the other. -/
def turn : Turn Entrance := fun i _ => runGame i.world i.frame

/-- The gas that the entry burned. The call itself costs at least 100. -/
def burnt [Hash] (i : Entrance) : Nat := 100 + (i.frame.gas - match run i.world i.frame with
  | some a => a.gasLeft
  | none => 0)

end Entrance

/-- Others did something, in the same transaction or in a later one, but did not enter the contract. They can do
    anything that leaves the code and the storage of the account alone. Its transient storage can be cleared, its
    balance can change. `Link` and `Time` say what the contract needs besides. -/
structure Between (me : Address) (Link : State → State → Prop) (Time : Nat → Prop) (j k : State) : Prop where
  code : k.ledger.code me = j.ledger.code me
  storage : k.ledger.state.current me = j.ledger.state.current me
  transient : k.ledger.state.transient me = j.ledger.state.transient me ∨ k.ledger.state.transient me = fun _ => 0
  link : Link j k
  time : Time (blockTime k)

/-- The account `x` keeps this code, if it has it. -/
def Lasts (code : Bytes) (x : Address) (j k : State) : Prop := j.ledger.code x = code → k.ledger.code x = code

/-- A history from one world on, with all entries in their order. The last world is missing if the code left the
    machine. `funds` says that an entry finds its payment. The machine sees to that for every entry, see
    `Entrance.sent` and `Entrance.called`, so no history is missing here. -/
inductive Among [Hash] (me : Address) (Link : State → State → Prop) (Time : Nat → Prop) :
    State → List Entrance → Option State → Prop
  | done (j : State) : Among me Link Time j [] (some j)
  /-- A failed entry has no effect. -/
  | enter {j : State} {i : Entrance} {a : Outcome} {l : List Entrance} {e : Option State}
      (between : Between me Link Time j i.world) (own : Own me i.frame) (sane : Sane i.world i.frame)
      (funds : i.frame.value ≤ i.world.ledger.balance me) (ran : run i.world i.frame = some a)
      (rest : Among me Link Time (if a.exit.success = true then a.pending else j) l e) : Among me Link Time j (i :: l) e
  | lost {j : State} {i : Entrance} (between : Between me Link Time j i.world) (own : Own me i.frame)
      (sane : Sane i.world i.frame) (funds : i.frame.value ≤ i.world.ledger.balance me) (ran : run i.world i.frame = none) : Among me Link Time j [i] none
  /-- A frame of others reverted, after the entries `l`. -/
  | undone {j k : State} {l l' : List Entrance} {e : Option State} (gone : Among me Link Time j l (some k))
      (rest : Among me Link Time j l' e) : Among me Link Time j (l ++ l') e

section
variable {Stage : Type} (K : Course Stage) (first : Stage) (Time : Nat → Prop)

/-- The stages that the specifications allow from `first` on. -/
inductive Course.Reaches : Stage → Prop
  | first : Reaches first
  | later {now : Nat} {s t : Stage} (past : Reaches s) (time : Time now) (moves : K.Later now s t) : Reaches t

/-- The entry found the contract in a stage that the specifications allow, and did what they say for it. -/
structure Course.Meets [Hash] (i : Entrance) : Prop where
  stage : ∃ s, K.Reaches first Time s ∧ K.At i.world s
  acts : ∀ a, run i.world i.frame = some a → ∀ s, K.At i.world s →
    ∃ t, K.At a.pending t ∧ K.Later i.time s t ∧ K.Does i.world i.frame a s t
  waits : run i.world i.frame = none → ∀ s, K.At i.world s → K.Waits i.world i.frame s

/-- A history is explained: every entry, also an undone one, and the stage at the end. -/
def Course.Explains [Hash] (l : List Entrance) (e : Option State) : Prop :=
  (∀ i ∈ l, K.Meets first Time i) ∧ ∀ k, e = some k → ∃ t, K.Reaches first Time t ∧ K.At k t

end

variable [H : Hash] {Stage : Type} {K : Course Stage} {me : Address} {asked : List Bytes} {Link : State → State → Prop}
  {Time : Nat → Prop} {first : Stage} {j : State} {l l' : List Entrance} {e : Option State}

omit H in
/-- A transaction pays the account before the account is entered. -/
theorem Entrance.sent {k : State} {f : Frame} (funds : f.value ≤ k.ledger.balance f.sender) :
    f.value ≤ (k.ledger.transfer f.sender f.owner f.value).balance f.owner := transfer_held _ funds

omit H in
/-- So does the code of any other account that calls it. -/
theorem Entrance.called [Hash] {p : Process} {t : Call} (act : step p = .enter t) (own : Own me t.child)
    (other : p.env.owner ≠ me) : t.child.value ≤ t.entry.ledger.balance me :=
  own.1 ▸ enter_apart act (own.1.symm ▸ other.symm)

theorem Among.explained (cert : K.Holds me asked) (next : ∀ {j k s}, K.At j s → Between me Link Time j k → K.At k s)
    (h : Among me Link Time j l e) (known : ∀ i ∈ l, ∀ x ∈ hashed i.world (start i.world i.frame), x ∈ asked)
    {s : Stage} (past : K.Reaches first Time s) (at_ : K.At j s) : K.Explains first Time l e := by
  induction h generalizing s with
  | done j => exact ⟨nofun,fun k eq => by cases eq; exact ⟨s,past,at_⟩⟩
  | @enter j i a l e between own sane funds ran rest ih =>
    have mine := known i List.mem_cons_self
    have here := next at_ between
    have ⟨t,ready,moves,_⟩ := cert.frame own sane funds mine ran here
    have ⟨each,end_⟩ : K.Explains first Time l e := by
      by_cases ok : a.exit.success = true
      · rw [ite_eq_left ok] at ih
        exact ih (fun u m => known u (List.mem_cons_of_mem _ m)) (past.later between.time moves) ready
      · rw [ite_eq_right ok] at ih
        exact ih (fun u m => known u (List.mem_cons_of_mem _ m)) past at_
    refine ⟨List.forall_mem_cons.mpr ⟨⟨⟨s,past,here⟩,fun b go u at' => ?_,fun stop => ?_⟩,each⟩,end_⟩
    · exact cert.frame own sane funds mine go at'
    · rw [ran] at stop; cases stop
  | @lost j i between own sane funds ran =>
    have mine := known i List.mem_cons_self
    refine ⟨List.forall_mem_cons.mpr ⟨⟨⟨s,past,next at_ between⟩,fun b go => ?_,fun _ u at' => ?_⟩,nofun⟩,nofun⟩
    · rw [ran] at go; cases go
    · exact cert.waits own sane funds mine at' ran
  | undone _ _ ih ih' =>
    have ⟨a,_⟩ := ih (fun i m => known i (List.mem_append_left _ m)) past at_
    have ⟨b,end_⟩ := ih' (fun i m => known i (List.mem_append_right _ m)) past at_
    exact ⟨fun i m => (List.mem_append.mp m).elim (a i) (b i),end_⟩

theorem Among.owned (h : Among me Link Time j l e) : ∀ i ∈ l, Own me i.frame := by
  induction h with
  | done => nofun
  | enter _ own _ _ _ _ ih => exact List.forall_mem_cons.mpr ⟨own,ih⟩
  | lost _ own => exact List.forall_mem_cons.mpr ⟨own,nofun⟩
  | undone _ _ ih ih' => exact fun i m => (List.mem_append.mp m).elim (ih i) (ih' i)

/-- A list that is played to its end asks for the hashes of all its entries. -/
private theorem hashes_append (all : ∀ i ∈ l, run i.world i.frame ≠ none) (j : State) :
    ∃ k, hashedRuns Entrance.turn (l ++ l') j = hashedRuns Entrance.turn l j ++ hashedRuns Entrance.turn l' k := by
  induction l generalizing j with
  | nil => exact ⟨j,rfl⟩
  | cons i l ih =>
    cases ran : run i.world i.frame with
    | none => exact absurd ran (all i List.mem_cons_self)
    | some a =>
      have ⟨k,eq⟩ := ih (fun u m => all u (List.mem_cons_of_mem _ m)) a.pending
      refine ⟨k,?_⟩
      simp only [List.cons_append,hashedRuns,Entrance.turn,runGame_eval,ran,List.append_assoc] at eq ⊢
      rw [eq]

theorem Among.hashes (h : Among me Link Time j l e) :
    (e ≠ none → ∀ i ∈ l, run i.world i.frame ≠ none) ∧
    ∀ k, ∀ i ∈ l, ∀ x ∈ (runGame i.world i.frame).asked H, x ∈ hashedRuns Entrance.turn l k := by
  induction h with
  | done => exact ⟨fun _ => nofun,fun _ => nofun⟩
  | @enter j i a l e between own sane _ ran rest ih =>
    refine ⟨fun some_ => List.forall_mem_cons.mpr ⟨by rw [ran]; nofun,ih.1 some_⟩,fun k => List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
    · exact fun x m => List.mem_append_left _ m
    · intro u mu x m
      refine List.mem_append_right _ ?_
      simp only [Entrance.turn,runGame_eval,ran]
      exact ih.2 _ u mu x m
  | lost => exact ⟨fun no => absurd rfl no,fun k => List.forall_mem_cons.mpr ⟨fun x m => List.mem_append_left _ m,nofun⟩⟩
  | @undone j m l l' e _ _ ih ih' =>
    have all := ih.1 nofun
    refine ⟨fun some_ i m => (List.mem_append.mp m).elim (all i) (ih'.1 some_ i),fun k i m x mx => ?_⟩
    have ⟨k',eq⟩ := hashes_append (l' := l') all k
    rw [eq]
    exact (List.mem_append.mp m).elim (fun m => List.mem_append_left _ (ih.2 k i m x mx))
      fun m => List.mem_append_right _ (ih'.2 k' i m x mx)

/-! ### The adversary

It is `Adversary`, but now it is everybody except the contract. It chooses every world that the contract is entered
in, and with it what other code did and which frames were undone. -/

namespace Adversary
variable (A : Adversary) (P : Package) (init : Bytes)

omit H in
def among : Game (List Entrance × Option (List Outcome × State)) :=
  (A.launch P init).bind fun b => play Entrance.turn (A.player b.1 b.2) A.rounds [] (after b)

omit H in
/-- The hashes it computed itself. -/
def alone (H : Hash) : Nat :=
  let b := (A.launch P init).eval H
  (A.order.asked H).length + Storage.offline (H := H) Entrance.turn (A.player b.1 b.2) A.rounds [] (after b)

omit H in
/-- The gas limit of the creation, and what all entries burned. -/
def burnt (H : Hash) : Nat :=
  ((A.launch P init).eval H).1.gas + (((A.among P init).eval H).1.map (@Entrance.burnt H)).sum

theorem entrance_count (i : Entrance) (j : State) : 30 * ((Entrance.turn i j).asked H).length ≤ i.burnt := by
  unfold Entrance.burnt Entrance.turn
  cases ran : run i.world i.frame with
  | none => have := runGame_count (H := H) i.world i.frame; dsimp only; omega
  | some a => have := runGame_spent ran; dsimp only; omega

omit H in
theorem among_hashes (H : Hash) : ((A.among P init).asked H).length ≤ A.alone P init H + A.burnt P init H / 30 := by
  have made := birthGame_count (H := H) (A.order.eval H) (P.initcode init (A.order.eval H))
  have played := play_count (H := H) Entrance.turn Entrance.burnt (fun i j => entrance_count i j)
    (A.player ((A.launch P init).eval H).1 ((A.launch P init).eval H).2) A.rounds [] (after ((A.launch P init).eval H))
  unfold alone burnt
  rw [among,Game.asked_bind,Game.eval_bind,List.length_append,launch_asked,List.length_append]
  have who : ((A.launch P init).eval H).1 = A.order.eval H := by rw [launch_eval]
  dsimp only at played ⊢
  rw [who] at played ⊢
  omega

omit H in
/-- `Adversary.sound` for entries. -/
theorem among_sound (R : Risk) (plain : R.named = []) (Good : Hash → Order → List Entrance → Prop)
    (conforms : ∀ (H : Hash) (asked : List Bytes) (o : Order) (l : List Entrance),
      (∀ b ∈ (birthGame o (P.initcode init o)).asked H, b ∈ asked) →
      (∀ j, birth (H := H) o (P.initcode init o) = some (.created j) →
        ∀ b ∈ hashedRuns (H := H) Entrance.turn l j, b ∈ asked) →
      ¬ Collides H R asked → Good H o l)
    (queries gas : Nat) (less : ∀ H, A.alone P init H ≤ queries) (cheap : ∀ H, A.burnt P init H ≤ gas)
    {domain : List Bytes} (nodup : domain.Nodup) (cover : ∀ H, ∀ p ∈ (A.among P init).asked H, p ∈ domain) (H : Hash) :
    Pr domain H (fun K => ¬ Good K (A.order.eval K) ((A.among P init).eval K).1) ≤
      ((R.cost (queries + gas/30) : Nat) : Rat) / (2^256 : Nat) := by
  have := launch_sound R plain Entrance.turn (A.launch P init) after
    (fun K b l _ => Good K b.1 l)
    (by
      intro K l safe
      rw [launch_eval] at safe ⊢
      rw [launch_asked] at safe
      refine conforms K _ _ l (fun b m => List.mem_append_left _ (List.mem_append_right _ m)) ?_ safe
      intro j done b m
      refine List.mem_append_right _ ?_
      rw [after]
      simp only [done]
      exact m)
    (fun b => A.player b.1 b.2) A.rounds (queries + gas/30)
    (fun K => Nat.le_trans (A.among_hashes P init K) (Nat.add_le_add (less K) (Nat.div_le_div_right (cheap K)))) nodup cover H
  simpa only [among,Game.eval_bind,launch_eval] using this

end Adversary

/-! ### From the creation on -/

omit H in
/-- A creation moves ether and takes no time. -/
theorem birth_after [H : Hash] {o : Order} {c : Bytes} (lawful : o.Lawful) (h : birth o c = some (.created j)) :
    blockTime j = blockTime o.world ∧ supply j.ledger.balance = supply o.world.ledger.balance := by
  unfold birth at h
  split at h
  · cases h
  cases done : World.Execution.eval (o.entry c) (start (o.entry c) (o.frame c)) with
  | none => rw [done] at h; cases h
  | some out =>
    rw [done] at h
    have ran : run (o.entry c) (o.frame c) = some out := by
      unfold run
      rw [ite_eq_right (by rw [show (o.frame c).codeAt = o.me from rfl,lawful.native]; decide)]
      exact done
    have same : blockTime (o.entry c) = blockTime o.world := by
      unfold blockTime Order.entry World.Calls.Ledger.transfer
      dsimp only
      split <;> rfl
    have ether := (supply_run ran).trans (supply_transfer _ lawful.funds)
    obtain ⟨k,e,left,seen⟩ := out
    cases e with
    | returned code =>
      unfold Birth.settle at h
      dsimp only at h
      split at h
      · cases h; exact ⟨(ran_time ran).trans same,ether⟩
      · cases h
    | reverted | exception | refused => cases h

/-- `Package.Conforms` for a contract in stages. A creation in any world, by a transaction or by other code, begins
    with the stage `first s`, and every history after it is explained. `Begins` is what the world has to have besides, right
    after the creation. -/
def Package.Unfolds (P : Package) (init : Bytes) {Stage : Type} (K : Hash → List Bytes → Address → Course Stage)
    (first : Spec.State → Stage) (Begins : Address → State → Prop) (Link : Address → State → State → Prop) (Time : Nat → Prop) [H : Hash] (need : Nat) (o : Order)
    (l : List Entrance) : Prop :=
  o.Lawful → P.Ticks (blockTime o.world) → Time (blockTime o.world) →
    ∃ asked b, birth o (P.initcode init o) = some b ∧ ¬ Collides H P.layout.risk asked ∧
      P.Begins init asked need o b ∧
      ((P.initcode init o).length ≤ 49152 → o.intrinsic (P.initcode init o) + need ≤ o.gas → P.Settles init asked o b) ∧
      ∀ j e, b = .created j → Begins o.me j → Among o.me (Link o.me) Time j l e →
        (∀ i ∈ l, ∀ p ∈ (runGame i.world i.frame).asked H, p ∈ asked) ∧
        ∀ s, P.At asked (account o.me j) (.idle s) → (K H asked o.me).Explains (first s) Time l e

/-- `Open.Guarantee` for a contract in stages. -/
structure Package.Pledge (P : Package) (init : Bytes) (need : Nat) {Stage : Type}
    (K : Hash → List Bytes → Address → Course Stage) (first : Spec.State → Stage) (Begins : Address → State → Prop)
    (Link : Address → State → State → Prop) (Time : Nat → Prop) : Prop where
  /-- Every bound of the statement fits a block. -/
  affordable : P.Affordable init need
  /-- No two methods share a selector. -/
  wire : Abi.static P.spec = true
  usual : P.Usual
  /-- For every hash function, a creation and a history in which no two hashed inputs collide. -/
  exact : ∀ [H : Hash] (asked : List Bytes) (o : Order) (l : List Entrance),
    (∀ b ∈ (birthGame o (P.initcode init o)).asked H, b ∈ asked) →
    (∀ j, birth o (P.initcode init o) = some (.created j) → ∀ b ∈ hashedRuns Entrance.turn l j, b ∈ asked) →
    ¬ Collides H P.layout.risk asked → P.Unfolds init K first Begins Link Time need o l
  /-- For a random hash, an adversary that computes at most `queries` hashes and makes the contract burn at most
      `gas` gas almost never sees anything else. -/
  likely : ∀ (A : Adversary) (queries gas : Nat),
    (∀ H, A.alone P init H ≤ queries) → (∀ H, A.burnt P init H ≤ gas) → P.layout.named = [] →
    ∀ {domain : List Bytes}, domain.Nodup → (∀ H, ∀ p ∈ (A.among P init).asked H, p ∈ domain) →
    ∀ H, Pr domain H (fun G =>
        ¬ P.Unfolds init K first Begins Link Time (H := G) need (A.order.eval G) ((A.among P init).eval G).1) ≤
      ((P.layout.risk.cost (queries + gas/30) : Nat) : Rat) / (2^256 : Nat)

omit H in
/-- What the stages, the creation and the prices have to say together. -/
theorem Package.pledge {P : Package} {init : Bytes} {need : Nat} {K : Hash → List Bytes → Address → Course Stage}
    {first : Spec.State → Stage} {Begins : Address → State → Prop} {Link : Address → State → State → Prop} {Time : Nat → Prop}
    (creation : P.Constructor init need) (affordable : P.Affordable init need) (wire : Abi.static P.spec = true)
    (holds : ∀ (H : Hash) (asked : List Bytes) (me : Address), ¬ Collides H P.layout.risk asked →
      World.Calls.precompile me = false → (K H asked me).Holds me asked)
    (start_ : ∀ (H : Hash) {asked : List Bytes} {me : Address} {j : State} {s : Spec.State}, Time (blockTime j) → Begins me j →
      P.At asked (account me j) (.idle s) → (K H asked me).At j (first s))
    (next : ∀ (H : Hash) {asked : List Bytes} {me : Address} {j k : State} {s : Stage}, (K H asked me).At j s →
      Between me (Link me) Time j k → (K H asked me).At k s) :
    P.Pledge init need K first Begins Link Time := by
  have lives : ∀ (H : Hash) (asked : List Bytes) (o : Order) (l : List Entrance),
      (∀ b ∈ (birthGame o (P.initcode init o)).asked H, b ∈ asked) →
      (∀ j, birth (H := H) o (P.initcode init o) = some (.created j) →
        ∀ b ∈ hashedRuns (H := H) Entrance.turn l j, b ∈ asked) →
      ¬ Collides H P.layout.risk asked → P.Unfolds init K first Begins Link Time (H := H) need o l := by
    intro H asked o l made called safe ok tick time
    obtain ⟨b,done,begins⟩ := creation.creates ok tick made safe
    refine ⟨asked,b,done,safe,begins,begins.decided,fun j e eq there among => ?_⟩
    subst eq
    have all : ∀ i ∈ l, ∀ p ∈ (runGame i.world i.frame).asked H, p ∈ asked := fun i m p mp =>
      called j done p (among.hashes.2 j i m p mp)
    refine ⟨all,fun s ready => ?_⟩
    have same : blockTime j = blockTime o.world := (birth_after ok done).1
    refine among.explained (holds H asked o.me safe ok.native) (next H) (fun i m x mx => ?_) .first
      (start_ H (by rw [same]; exact time) there ready)
    have own := among.owned i m
    exact all i m x (by rw [runGame_asked H (by rw [own.2]; exact ok.native)]; exact mx)
  exact ⟨affordable,wire,creation.usual,fun asked o l made called safe => lives _ asked o l made called safe,
    fun A queries gas less cheap plain _ nodup cover H =>
      A.among_sound P init P.layout.risk plain (fun G o l => P.Unfolds init K first Begins Link Time (H := G) need o l)
        lives queries gas less cheap nodup cover H⟩

end Hence.Core
