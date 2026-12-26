import Hence.Core.Sound.Warm
import Hence.Core.Sound.Still
import Hence.Core.Sound.Contained
import Hence.Core.Sound.Family

/-! Every history is explained.

The proof follows the rules of `History`. Between two rules each of our
contracts is in a phase of its specification, whoever ran in between. Our own
code is not at a phase while it runs, so its frame is followed as a `Path`, to
which the certificate of its runtime applies at the end.

Contracts with a wrong callee are followed as well, but nothing is claimed about their state.
All that matters is that their code stays inside the modelled instructions. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

section
variable {P : Package} [Hash] {asked : List Bytes} {me : Address} {now : Nat}

/-- A phase is a matter of the code and of the storage, and more ether never hurts. -/
theorem Package.At.like {x y : Account} {φ : Phase} (h : P.At asked x φ) (code : y.code = x.code)
    (storage : y.storage = x.storage) (transient : y.transient = x.transient) (ether : P.spec.owes ≠ none → x.balance ≤ y.balance) : P.At asked y φ := by
  obtain ⟨xc,xs,xt,_,_,_⟩ := x
  obtain ⟨yc,ys,yt,_,_,_⟩ := y
  cases code
  cases storage
  cases transient
  exact ⟨h.code,h.fixed,h.words,h.brief,h.quiet,h.keyed,h.phase,fun s e o owes => (h.covered s e o owes).more (ether (by rw [owes]; nofun))⟩

theorem Package.like_rel {x y : Account} (code : y.code = x.code) (storage : y.storage = x.storage)
    (transient : y.transient = x.transient) (time : y.time = x.time) (ether : P.spec.owes ≠ none → x.balance ≤ y.balance) : (P.rules asked me).Rel x y :=
  ⟨transient,time,code,fun φ h => ⟨φ,h.like code storage transient ether,.refl φ,fun _ => ⟨storage,ether⟩⟩⟩

theorem Package.rel_refl {x : Account} : (P.rules asked me).Rel x x := Package.like_rel rfl rfl rfl rfl fun _ => Nat.le_refl _

/-- The payment of a call only adds. -/
theorem Package.rel_paid {a : Address} {j : State} {f : Frame} : (P.rules asked me).Rel (prior a j f) (account a j) :=
  Package.like_rel rfl rfl rfl rfl fun _ => Nat.sub_le _ _

theorem Package.rel_trans {x y z : Account} : (P.rules asked me).Rel x y → (P.rules asked me).Rel y z →
    (P.rules asked me).Rel x z := fun ⟨e,t,c,one⟩ ⟨g,u,d,two⟩ => ⟨g.trans e,u.trans t,d.trans c,fun φ h => by
  obtain ⟨ψ,hψ,a,x⟩ := one φ h
  obtain ⟨χ,hχ,b,y⟩ := two ψ hψ
  refine ⟨χ,hχ,a.trans (t ▸ b),fun z => ?_⟩
  subst z
  cases a
  exact ⟨(y rfl).1.trans (x rfl).1,fun o => Nat.le_trans ((x rfl).2 o) ((y rfl).2 o)⟩⟩

end

namespace Open

/- The address is a concrete Keccak hash. Nothing here depends on its value. -/
attribute [local irreducible] EVM.Create.address

section
variable [H : Hash] {cs : List Child} {asked : List Bytes}

omit H in
theorem le_risk {cs : List Child} {C : Child} (mem : C ∈ cs) : C.package.layout.risk.Le (risk cs) := by
  induction cs with
  | nil => cases mem
  | cons D cs ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact Risk.le_left _ _
    · exact (ih m).trans (Risk.le_right _ _)

omit H in
theorem wider {H : Hash} {R S : Risk} (le : R.Le S) (h : Collides H R asked) : Collides H S asked := h.wider le fun _ m => m

theorem Path.trans {p q r : Process} {vs ws : List Talk} (a : Path asked p vs q) (b : Path asked q ws r) :
    Path asked p (vs ++ ws) r := by
  induction a with
  | here => exact b
  | next act asks _ ih => rw [List.append_assoc]; exact .next act asks (ih b)
  | call act _ ih => exact .call act (ih b)

/-! ### All our contracts at once -/

/-- What is known about a contract that rests, at a block time. `Since` is
    one choice. A property that needs increasing block times is another. -/
structure Lore where
  cs : List Child
  /-- Which contracts were there when the history began, and in which states. The limits hold after them. -/
  From : Origins
  fair : ∀ a C S, From a C = some S → ∀ s, S s → ∀ t, Onward C.package a s t → ∀ l ∈ C.package.limits, l.Holds t
  Holds : Child → Address → Nat → Spec.State → Prop
  /-- The block times that may follow each other. -/
  Ages : Nat → Nat → Prop
  reached : ∀ {C a now s}, Holds C a now s → Since C.package a (From a C) s
  born : ∀ {C : Child} {a now} {c : Spec.Ctx} {args : List Nat} {r : Spec.Outcome}, C ∈ cs → Genuine a now c →
    Spec.accepts C.package.spec.creation.inputs args = true →
    (C.package.spec.create c args).Permits [] (.success r) →
    From a C = none → Holds C a now r.state
  later : ∀ {C : Child} {a now s t}, C ∈ cs → Holds C a now s → C.package.Moves a now none s t → Holds C a now t
  /-- A contract without a lock looks idle during its own calls, in the state that the specification shows there. -/
  during : ∀ {C : Child} {a now s t} {c : Spec.Ctx} {i : Spec.Input}, C ∈ cs → Holds C a now s → C.package.guard = none →
    Genuine a now c → C.package.AtCall a now (C.package.turn none s c i) t → Holds C a now t
  ages : ∀ {C a now next s}, Holds C a now s → Ages now next → Holds C a next s
  /-- The contracts about which something is claimed. -/
  In : Group

theorem Since.later {P : Package} {me : Address} {now : Nat} {s t : Spec.State} : ∀ {o : Origin}, Since P me o s →
    P.Moves me now none s t → Since P me o t
  | none, h, moves => Reached.later h moves
  | some _, ⟨u,here,h⟩, moves => ⟨u,here,.later h moves⟩

theorem Since.during {P : Package} {me : Address} {now : Nat} {s t : Spec.State} {c : Spec.Ctx} {i : Spec.Input} :
    ∀ {o : Origin}, Since P me o s → P.guard = none → Genuine me now c → P.AtCall me now (P.turn none s c i) t →
      Since P me o t
  | none, h, free, real, shown => Reached.during h free real shown
  | some _, ⟨u,here,h⟩, free, real, shown => ⟨u,here,.during h free real shown⟩

/-- What `Guarantee` says. -/
def Lore.plain (cs : List Child) (G : Group) (F : Origins)
    (fair : ∀ a C S, F a C = some S → ∀ s, S s → ∀ t, Onward C.package a s t → ∀ l ∈ C.package.limits, l.Holds t) : Lore where
  cs := cs
  In := G
  From := F
  fair := fair
  Holds C a _ s := Since C.package a (F a C) s
  Ages _ _ := True
  reached := id
  born _ real args flow new := by rw [new]; exact .born real args flow
  later _ := .later
  during _ := .during
  ages h _ := h

/-- A contract of ours that rested when a visit began was in a state with this lore. -/
def Deed.Held [Hash] (K : Lore) (asked : List Bytes) : Deed → Prop
  | .visit v => ∃ φ, v.contract.package.At asked (prior v.frame.owner v.world v.frame) φ ∧
      ∀ s, φ = .idle s → K.Holds v.contract v.frame.owner (blockTime v.world) s
  | _ => True

/-- While a contract of ours runs, every contract of the family has its code whenever it calls somebody. -/
def Deed.Placed [Hash] (K : Lore) : Deed → Prop
  | .visit v => (v.frame.owner,v.contract) ∈ v.ours ∧ (∀ x ∈ v.ours, x.2 ∈ K.cs) ∧
      ∀ x ∈ v.talks, ∀ t b, x.result = .called t b → ∀ a D, (a,D) ∈ v.ours → D.package.Image (t.entry.ledger.code a)
  | _ => True

/-- What a contract of ours can learn about its caller or creator is possible in the machine. -/
def Deed.Real [Hash] : Deed → Prop
  | .visit v => Genuine v.frame.owner (blockTime v.world) (ctx v.world v.frame)
  | .birth C o _ => Genuine o.me (blockTime o.world) (ctx (o.entry (C.package.initcode C.init o)) (o.frame (C.package.initcode C.init o)))
  | .child _ _ value v => ¬ (v.reply (.create "" [] [] 0)).Fails → v.parent.env.owner ≠ v.fresh →
      Genuine v.fresh (blockTime v.parent.journal) (v.birth value)

structure Deed.Fits [Hash] (K : Lore) (asked : List Bytes) (d : Deed) : Prop where
  meets : d.Meets asked K.From
  held : d.Held K asked
  placed : d.Placed K
  real : d.Real

/-- Something is claimed about this. -/
def Deed.Claimed (K : Lore) : Deed → Prop
  | .visit v => K.In v.frame.owner v.contract
  | _ => True

/-- The contracts of the group found their callees in the group. -/
def Honors [Hash] (K : Lore) (asked : List Bytes) (l : List Deed) : Prop := Closed asked l K.In

/-- The contract rests, in a state about which this is known. -/
def Rests (K : Lore) (asked : List Bytes) (a : Address) (C : Child) (j : State) : Prop :=
  ∃ s, K.Holds C a (blockTime j) s ∧ C.package.At asked (account a j) (.idle s)

/-- `x` is the account in the world `j`. For a called contract it is the account before the payment. -/
structure Fine (K : Lore) (asked : List Bytes) (a : Address) (C : Child) (j : State) (x : Account := account a j) : Prop where
  known : C ∈ K.cs
  native : precompile a = false
  phase : ∃ φ, C.package.At asked x φ ∧ ∀ s, φ = .idle s → K.Holds C a (blockTime j) s

/-- What is known about each of our contracts, also outside of the group. -/
structure Settled (K : Lore) (a : Address) (C : Child) (j : State) : Prop where
  known : C ∈ K.cs
  native : precompile a = false
  code : C.package.Image (j.ledger.code a)

/-- What holds in every world of a history. While our code runs, its own
    account `but` is left out. `x` are the accounts in the world `j`. For a called contract that is the account before the payment. -/
structure Good (K : Lore) (asked : List Bytes) (but : Address → Prop) (r : Ours) (j : State)
    (x : Address → Account := (account · j)) : Prop where
  one : ∀ a C D, (a,C) ∈ r → (a,D) ∈ r → C = D
  solid : ∀ a C, (a,C) ∈ r → Settled K a C j
  each : ∀ a C, (a,C) ∈ r → ¬ but a → K.In a C → Fine K asked a C j (x a)
  ticks : ∀ C ∈ K.cs, C.package.Ticks (blockTime j)
  sized : Sized j
  there : ∀ a C, K.From a C ≠ none → (a,C) ∈ r

/-- How a world becomes another one within a transaction. -/
structure Evolves (K : Lore) (asked : List Bytes) (but : Address → Prop) (r : Ours) (j : State)
    (s : Ours) (k : State) (x : Address → Account := (account · j)) : Prop where
  kept : ∀ x ∈ r, x ∈ s
  codes : ∀ a C, (a,C) ∈ r → k.ledger.code a = j.ledger.code a
  old : ∀ a C, (a,C) ∈ r → ¬ but a → K.In a C → (C.package.rules asked a).Rel (x a) (account a k)
  new : ∀ a C, (a,C) ∈ s → (a,C) ∈ r ∨ ¬ but a ∧ Settled K a C k ∧ (K.In a C → Rests K asked a C k)
  warm : Warmer j k
  stays : CodeStays j k
  ether : supply k.ledger.balance ≤ supply j.ledger.balance
  time : blockTime k = blockTime j

/-- A static frame leaves our accounts alone. -/
def Quiet (static : Bool) (r : Ours) (j k : State) : Prop :=
  static = true → ∀ a C, (a,C) ∈ r → account a k = account a j

def Nobody (_ : Address) : Prop := False

variable {K : Lore} {but : Address → Prop} {r s u : Ours} {i j k : State} {a : Address} {C : Child}

theorem Rests.rel (h : Rests K asked a C j) (known : C ∈ K.cs) (rel : (C.package.rules asked a).Rel (account a j) (account a k)) :
    Rests K asked a C k := by
  obtain ⟨s,past,at_⟩ := h
  obtain ⟨ψ,after,later,_⟩ := rel.2.2.2 _ at_
  cases later with
  | idle moves =>
    have same : blockTime k = blockTime j := rel.2.1
    exact ⟨_,same ▸ K.later known past moves,after⟩

theorem Fine.rel {x : Account} (h : Fine K asked a C j x) (time : x.time = blockTime j) (rel : (C.package.rules asked a).Rel x (account a k)) :
    Fine K asked a C k := by
  obtain ⟨φ,at_,past⟩ := h.phase
  obtain ⟨ψ,after,later,_⟩ := rel.2.2.2 _ at_
  refine ⟨h.known,h.native,ψ,after,fun t e => ?_⟩
  subst e
  cases later with
  | idle moves =>
    have same : blockTime k = blockTime j := rel.2.1.trans time
    rw [time] at moves
    exact same ▸ K.later h.known (past _ rfl) moves

theorem Rests.fine (h : Rests K asked a C j) (known : C ∈ K.cs) (native : precompile a = false) : Fine K asked a C j := by
  obtain ⟨s,past,at_⟩ := h
  exact ⟨known,native,_,at_,fun t e => by cases e; exact past⟩

theorem Fine.code (h : Fine K asked a C j) : C.package.Image (j.ledger.code a) := by
  obtain ⟨φ,at_,_⟩ := h.phase
  exact at_.code

theorem Evolves.refl (r : Ours) (j : State) : Evolves K asked but r j r j :=
  ⟨fun _ h => h,fun _ _ _ => rfl,fun _ _ _ _ _ => Package.rel_refl,fun _ _ h => .inl h,.refl j,fun _ h => h,Nat.le_refl _,rfl⟩

/-- A call is paid. -/
theorem Evolves.paid {f : Frame} : Evolves K asked but r j r j (prior · j f) :=
  ⟨fun _ h => h,fun _ _ _ => rfl,fun _ _ _ _ _ => Package.rel_paid,fun _ _ h => .inl h,.refl j,fun _ h => h,Nat.le_refl _,rfl⟩

omit H in
theorem Settled.keep (h : Settled K a C j) (same : k.ledger.code a = j.ledger.code a) : Settled K a C k :=
  ⟨h.known,h.native,by rw [same]; exact h.code⟩

theorem Evolves.trans {x : Address → Account} (a : Evolves K asked but r i s j x) (b : Evolves K asked but s j u k) :
    Evolves K asked but r i u k x := by
  refine ⟨fun x h => b.kept x (a.kept x h),fun x C h => (b.codes x C (a.kept _ h)).trans (a.codes x C h),
    fun x C h n g => Package.rel_trans (a.old x C h n g) (b.old x C (a.kept _ h) n g),
    fun x C h => ?_,a.warm.trans b.warm,fun x h => b.stays x (a.stays x h),Nat.le_trans b.ether a.ether,b.time.trans a.time⟩
  rcases b.new x C h with h | h
  · rcases a.new x C h with h' | ⟨n,solid,rests⟩
    · exact .inl h'
    · exact .inr ⟨n,solid.keep (b.codes x C h),fun g => (rests g).rel solid.known (b.old x C h n g)⟩
  · exact .inr h

theorem Good.evolve {x : Address → Account} (good : Good K asked but r j x) (ev : Evolves K asked but r j s k x)
    (one : ∀ a C D, (a,C) ∈ s → (a,D) ∈ s → C = D) (sized : Sized k)
    (time : ∀ a, (x a).time = blockTime j := by exact fun _ => rfl) : Good K asked but s k := by
  refine ⟨one,fun a C h => ?_,fun a C h n g => ?_,fun C h => by rw [ev.time]; exact good.ticks C h,sized,
    fun a C h => ev.kept _ (good.there a C h)⟩
  · rcases ev.new a C h with h | ⟨_,solid,_⟩
    · exact (good.solid a C h).keep (ev.codes a C h)
    · exact solid
  · rcases ev.new a C h with h | ⟨_,solid,rests⟩
    · exact (good.each a C h n g).rel (time a) (ev.old a C h n g)
    · exact (rests g).fine solid.known solid.native

/-- Nothing about our accounts changed except that their ether may have grown. -/
theorem Evolves.same (alike : ∀ a C, (a,C) ∈ r → ¬ but a → k.ledger.code a = j.ledger.code a ∧
      k.ledger.state.current a = j.ledger.state.current a ∧ k.ledger.state.transient a = j.ledger.state.transient a ∧
      (C.package.spec.owes ≠ none → j.ledger.balance a ≤ k.ledger.balance a))
    (codes : ∀ a C, (a,C) ∈ r → k.ledger.code a = j.ledger.code a) (warm : Warmer j k) (stays : CodeStays j k)
    (ether : supply k.ledger.balance ≤ supply j.ledger.balance) (time : blockTime k = blockTime j) :
    Evolves K asked but r j r k :=
  ⟨fun _ h => h,codes,fun a C h n _ => have ⟨x,y,z,e⟩ := alike a C h n; Package.like_rel x y z time e,
    fun _ _ h => .inl h,warm,stays,ether,time⟩

/-- A new contract appears. -/
theorem Evolves.add {n : Address} {D : Child} (ev : Evolves K asked but r j r k) (other : ¬ but n) (known : D ∈ K.cs)
    (native : precompile n = false) (rests : Rests K asked n D k) : Evolves K asked but r j ((n,D) :: r) k := by
  refine ⟨fun _ h => List.mem_cons_of_mem _ h,ev.codes,ev.old,fun a E h => ?_,ev.warm,ev.stays,ev.ether,ev.time⟩
  rcases List.mem_cons.mp h with e | h
  · cases e
    exact .inr ⟨other,⟨known,native,(rests.fine known native).code⟩,fun _ => rests⟩
  · exact .inl h

omit H in
theorem one_add {n : Address} {D : Child} (one : ∀ a C D, (a,C) ∈ r → (a,D) ∈ r → C = D)
    (fresh : ∀ a E, (a,E) ∈ r → a ≠ n) : ∀ a E F, (a,E) ∈ (n,D) :: r → (a,F) ∈ (n,D) :: r → E = F := by
  intro a E F h g
  rcases List.mem_cons.mp h with e | h <;> rcases List.mem_cons.mp g with e' | g
  · cases e; cases e'; rfl
  · cases e; exact absurd rfl (fresh _ _ g)
  · cases e'; exact absurd rfl (fresh _ _ h)
  · exact one a E F h g

omit H in
theorem Quiet.trans {static : Bool} (a : Quiet static r i j) (sub : ∀ x ∈ r, x ∈ s) (b : Quiet static s j k) :
    Quiet static r i k := fun ro x C h => (b ro x C (sub _ h)).trans (a ro x C h)

/-! ### Creations by others -/

omit H in
theorem transfer_only {S : Type} (l : Ledger S) (a b : Address) (v : Nat) :
    (l.transfer a b v).state = l.state ∧ (l.transfer a b v).code = l.code := by
  unfold Ledger.transfer; split <;> exact ⟨rfl,rfl⟩

omit H in
/-- What the constructor of a creation transaction can learn. -/
theorem birth_genuine [Hash] {o : Order} {c : Bytes} (lawful : o.Lawful) :
    Genuine o.me (blockTime o.world) (ctx (o.entry c) (o.frame c)) := by
  have all : supply (o.entry c).ledger.balance < modulus :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq (supply_transfer _ lawful.funds)) lawful.ether
  refine ⟨rfl,o.sender.isLt,Nat.lt_of_le_of_lt (Nat.le_trans lawful.funds (le_supply _ _)) lawful.ether,
    Nat.lt_of_le_of_lt (le_supply _ _) all,?_,o.world.ledger.state.timestamp.isLt,transfer_held _ lawful.funds⟩
  change (o.world.ledger.transfer o.sender o.me o.value).state.timestamp.val = _
  rw [(transfer_only ..).1]; rfl

/-- The same for a constructor that our code runs. -/
theorem child_genuine {p q : Process} {value : Nat} {c : Bytes} (made : Creates p) (act : LocalCreate.step p = .next q)
    (makes : (Talk.mk p (.created q)).makes = some (value,c)) (worked : ¬ (raised p q).Fails)
    (apart : p.env.owner ≠ (Talk.mk p (.created q)).fresh) (ether : supply p.journal.ledger.balance < modulus) :
    Genuine (Talk.mk p (.created q)).fresh (blockTime p.journal) ((Talk.mk p (.created q)).birth value) := by
  obtain ⟨v,off,size,rest,stack,go⟩ := create_step made act
  unfold Talk.makes at makes
  rw [stack] at makes
  cases makes
  have funds : value ≤ p.journal.ledger.balance p.env.owner := by
    unfold LocalCreate.create at go
    dsimp only at go
    split at go
    · contradiction
    split at go
    · cases go; exact absurd trivial worked
    next room => omega
  have held {x : Address} (ne : p.env.owner ≠ x) : p.journal.ledger.balance x + value < modulus := by
    have all := supply_transfer p.journal.ledger (dst := x) funds
    refine Nat.lt_of_le_of_lt (Nat.le_trans ?_ (le_supply _ x)) (all ▸ ether)
    unfold Ledger.transfer
    by_cases zero : value = 0
    · rw [ite_eq_left (.inl zero),zero]; exact Nat.le_refl _
    · rw [ite_eq_right (not_or.mpr ⟨zero,ne⟩)]
      dsimp only
      rw [ite_eq_right ne.symm,ite_eq_left rfl]
      exact Nat.le_refl _
  exact ⟨rfl,p.env.owner.isLt,Nat.lt_of_le_of_lt (Nat.le_trans funds (le_supply _ _)) ether,held apart,rfl,
    p.journal.ledger.state.timestamp.isLt,Nat.le_add_left _ _⟩

/-- From `j` to `k` nothing changed but the account `me`. -/
structure Apart (me : Address) (j k : State) : Prop where
  others : ∀ a, a ≠ me → account a k = account a j
  warm : Warmer j k
  spent : supply k.ledger.balance = supply j.ledger.balance
  time : blockTime k = blockTime j
  code : k.ledger.code = j.ledger.code

/-- A run without calls. -/
theorem Straight.apart {n : Nat} {entry : State} {p : Process} {a : Outcome} (alone : Straight n p)
    (ran : drive entry n p = some a) (good : a.exit.success = true) : Apart p.env.owner p.journal a.pending := by
  induction n generalizing p with
  | zero => cases ran
  | succ n ih =>
    rw [Straight] at alone
    rw [drive] at ran
    cases act : step p with
    | unsupported | enter => rw [act] at alone; exact alone.elim
    | halt e left =>
      rw [act] at ran
      cases ran
      change e.success = true at good
      unfold close
      rw [ite_eq_left good]
      exact ⟨fun _ _ => rfl,.refl _,rfl,rfl,rfl⟩
    | next q =>
      rw [act] at alone ran
      have ⟨_,ne⟩ := other_than p.env.owner
      have rest := ih alone ran
      rw [(foreign_next ne act).2] at rest
      exact ⟨fun x ne => (rest.others x ne).trans (foreign_next (Ne.symm ne) act).1,(next_warm act).trans rest.warm,
        rest.spent.trans (supply_next act),rest.time.trans (next_time act),rest.code.trans (next_code act)⟩

/-- A constructor changes the storage of the new account and nothing else. -/
theorem birth_world {o : Order} (alone : C.package.Alone C.init) (lawful : o.Lawful)
    (made : birth o (C.package.initcode C.init o) = some (.created k)) :
    (∀ a, a ≠ o.me → k.ledger.code a = o.world.ledger.code a ∧
      k.ledger.state.current a = o.world.ledger.state.current a ∧
      k.ledger.state.transient a = o.world.ledger.state.transient a ∧
      (a ≠ o.sender → k.ledger.balance a = o.world.ledger.balance a)) ∧
    Warmer o.world k ∧ supply k.ledger.balance ≤ supply o.world.ledger.balance ∧
    blockTime k = blockTime o.world ∧ (Sized o.world → Sized k) := by
  generalize code : C.package.initcode C.init o = c at made
  unfold birth at made
  split at made
  · cases made
  next fits =>
  have straight := alone lawful (by rw [code]; omega) ((o.frame c).gas+1)
  rw [code] at straight
  cases ran : eval (o.entry c) (start (o.entry c) (o.frame c)) with
  | none => rw [ran] at made; cases made
  | some b =>
  rw [ran] at made
  obtain ⟨j,e,left,seen⟩ := b
  cases e with
  | exception | reverted | refused => cases made
  | returned text =>
  change (if _ then _ else _) = _ at made
  split at made
  next ok =>
    cases made
    have same : Apart o.me (o.entry c) j := Straight.apart straight ran rfl
    have ⟨state,codes⟩ := transfer_only o.world.ledger o.sender o.me o.value
    refine ⟨fun a ne => ?_,⟨same.warm.accounts,same.warm.slots⟩,?_,?_,fun sized a => ?_⟩
    · have := same.others a ne
      refine ⟨?_,(congrArg Account.storage this).trans ?_,(congrArg Account.transient this).trans ?_,fun src => (congrArg Account.balance this).trans ?_⟩
      · change (if a = o.me then _ else j.ledger.code a) = _
        rw [ite_eq_right ne,same.code]
        change (if a = o.me then _ else (o.world.ledger.transfer o.sender o.me o.value).code a) = _
        rw [ite_eq_right ne,codes]
      · change (o.world.ledger.transfer o.sender o.me o.value).state.current a = _
        rw [state]
      · change (o.world.ledger.transfer o.sender o.me o.value).state.transient a = _
        rw [state]
      · change (o.world.ledger.transfer o.sender o.me o.value).balance a = _
        unfold Ledger.transfer
        split
        · rfl
        · dsimp only; rw [ite_eq_right ne,ite_eq_right src]
    · exact Nat.le_of_eq (same.spent.trans (supply_transfer _ lawful.funds))
    · refine same.time.trans ?_
      change (o.world.ledger.transfer o.sender o.me o.value).state.timestamp.val = _
      rw [state]; rfl
    · change (if a = o.me then _ else j.ledger.code a).length < _
      split
      · exact valid_short ok.1
      next ne =>
        rw [same.code]
        change (if a = o.me then _ else (o.world.ledger.transfer o.sender o.me o.value).code a).length < _
        rw [ite_eq_right ne,codes]; exact sized a
  · cases made

/-! ### Where a visit starts -/

/-- `u` was entered during a call that `v` made, by no other visit of the same
    contract. Then the phase of the contract follows from the phase in the call. -/
def Visit.Inside (asked : List Bytes) (u : Visit) (t : Call) : Prop :=
  (u.contract.package.rules asked u.frame.owner).Rel (prior u.frame.owner t.entry t.child) (prior u.frame.owner u.world u.frame)

/-- A visit finds the contract at rest, or in a call that another visit made. -/
inductive Visit.Comes (asked : List Bytes) (l : List Deed) (u : Visit) : Prop
  | rests (s : Spec.State) (at_ : u.contract.package.At asked (prior u.frame.owner u.world u.frame) (.idle s))
  | within (v : Visit) (mem : .visit v ∈ l) (contract : v.contract = u.contract) (owner : v.frame.owner = u.frame.owner)
      (p : Process) (t : Call) (b : Outcome) (made : ⟨p,.called t b⟩ ∈ v.talks) (inside : u.Inside asked t)

/-- The same for a part of the log that begins with the contracts `r` and the
    accounts `x`. `vs` are the talks of the running frame, which is not in the log yet. -/
inductive Link (asked : List Bytes) (but : Address → Prop) (r : Ours) (x : Address → Account) (vs : List Talk) (l : List Deed)
    (u : Visit) : Prop
  | known (h : u.Comes asked l)
  | here (other : ¬ but u.frame.owner) (mem : (u.frame.owner,u.contract) ∈ r)
      (rel : (u.contract.package.rules asked u.frame.owner).Rel (x u.frame.owner) (prior u.frame.owner u.world u.frame))
  | running (own : but u.frame.owner) (one : ∀ D, (u.frame.owner,D) ∈ r → D = u.contract)
      (p : Process) (t : Call) (b : Outcome) (made : ⟨p,.called t b⟩ ∈ vs) (inside : u.Inside asked t)

/-- What is claimed about a part of the log. -/
structure Told (K : Lore) (asked : List Bytes) (but : Address → Prop) (r : Ours) (x : Address → Account) (vs : List Talk)
    (l : List Deed) : Prop where
  fits : ∀ d ∈ l, d.Claimed K → d.Fits K asked
  links : ∀ u, .visit u ∈ l → K.In u.frame.owner u.contract → Link asked but r x vs l u
  /-- Also outside of the group nobody leaves the modelled instructions. -/
  exact : ∀ u, .visit u ∈ l → u.exact = true

section
variable {x : Address → Account} {vs ws : List Talk} {l l' : List Deed} {u : Visit}

theorem Visit.Comes.more (h : u.Comes asked l) (sub : ∀ d ∈ l, d ∈ l') : u.Comes asked l' := by
  cases h with
  | rests s at_ => exact .rests s at_
  | within v mem contract owner p t b made inside => exact .within v (sub _ mem) contract owner p t b made inside

theorem Link.more (h : Link asked but r x vs l u) (sub : ∀ d ∈ l, d ∈ l') (tail : ∀ v ∈ vs, v ∈ ws) :
    Link asked but r x ws l' u := by
  cases h with
  | known h => exact .known (h.more sub)
  | here other mem rel => exact .here other mem rel
  | running own one p t b made inside => exact .running own one p t b (tail _ made) inside

theorem Rests.prior (h : Rests K asked u.frame.owner u.contract j) (known : u.contract ∈ K.cs)
    (rel : (u.contract.package.rules asked u.frame.owner).Rel (account u.frame.owner j) (prior u.frame.owner u.world u.frame)) :
    u.Comes asked l := by
  obtain ⟨s,_,at_⟩ := h
  obtain ⟨ψ,after,later,_⟩ := rel.2.2.2 _ at_
  cases later with
  | idle => exact .rests _ after

theorem Link.back (h : Link asked but s (account · k) vs l u) (g : K.In u.frame.owner u.contract) (ev : Evolves K asked but r j s k x) :
    Link asked but r x vs l u := by
  cases h with
  | known h => exact .known h
  | here other mem rel =>
    rcases ev.new _ _ mem with old | ⟨_,solid,rests⟩
    · exact .here other old (Package.rel_trans (ev.old _ _ old other g) rel)
    · exact .known ((rests g).prior solid.known rel)
  | running own one p t b made inside => exact .running own (fun D m => one D (ev.kept _ m)) p t b made inside

theorem Honors.left (h : Honors K asked (l ++ l')) : Honors K asked l := fun v m => h v (List.mem_append_left _ m)

theorem Honors.right (h : Honors K asked (l ++ l')) : Honors K asked l' := fun v m => h v (List.mem_append_right _ m)

theorem Told.nil : Told K asked but r x vs [] :=
  ⟨fun _ m => absurd m List.not_mem_nil,fun _ m => absurd m List.not_mem_nil,fun _ m => absurd m List.not_mem_nil⟩

theorem Told.append (a : Told K asked but r x vs l) (ev : Evolves K asked but r j s k x)
    (y : Told K asked but s (account · k) ws l') (left : ∀ v ∈ vs, v ∈ ws) : Told K asked but r x ws (l ++ l') :=
  ⟨fun d m => (List.mem_append.mp m).elim (a.fits d) (y.fits d),fun u m g => (List.mem_append.mp m).elim
    (fun m => (a.links u m g).more (fun _ => List.mem_append_left _) left)
    (fun m => ((y.links u m g).back g ev).more (fun _ => List.mem_append_right _) fun _ m => m),
    fun u m => (List.mem_append.mp m).elim (a.exact u) (y.exact u)⟩

theorem Told.back (a : Told K asked but s (account · k) vs l) (ev : Evolves K asked but r j s k x) (tail : ∀ v ∈ vs, v ∈ ws) :
    Told K asked but r x ws l := ⟨a.fits,fun u m g => ((a.links u m g).back g ev).more (fun _ m => m) tail,a.exact⟩

/-- A deed that is no visit. -/
theorem Told.one {d : Deed} (fits : d.Fits K asked) (plain : ∀ u, d ≠ .visit u) : Told K asked but r x vs [d] :=
  ⟨fun _ m _ => List.mem_singleton.mp m ▸ fits,fun u m => absurd (List.mem_singleton.mp m).symm (plain u),
    fun u m => absurd (List.mem_singleton.mp m).symm (plain u)⟩

end

/-! ### The induction

One statement for each kind of code. `Seen` is about our own frame from any of
its instructions on, `Answered` about a call, `Passed` about other code. -/

/-- A step of the world, as the caller sees it. -/
structure Went (K : Lore) (asked : List Bytes) (static : Bool) (w v : Chain) (x : Address → Account := (account · w.state)) : Prop where
  good : Good K asked Nobody v.ours v.state
  moved : Evolves K asked Nobody w.ours w.state v.ours v.state x
  quiet : Quiet static w.ours w.state v.state

def Passed (K : Lore) (asked : List Bytes) (static : Bool) (w : Chain) (l : List Deed) (v : Chain) : Prop :=
  Good K asked Nobody w.ours w.state → supply w.state.ledger.balance < modulus → Honors K asked l →
    Told K asked Nobody w.ours (account · w.state) [] l ∧ Went K asked static w v

def Answered (K : Lore) (asked : List Bytes) (r : Ours) (j : State) (f : Frame) (l : List Deed)
    (a : Outcome) (s : Ours) : Prop :=
  Good K asked Nobody r j (prior · j f) → Sane j f → (∀ C, (f.owner,C) ∈ r → f.value ≤ j.ledger.balance f.owner) → Honors K asked l →
    Told K asked Nobody r (prior · j f) [] l ∧ a.gasLeft ≤ f.gas ∧ (data a.exit).length < 2^64 ∧
    a.pending = (settle ⟨j,r⟩ s a).state ∧ Went K asked f.readOnly ⟨j,r⟩ (settle ⟨j,r⟩ s a) (prior · j f) ∧
    ∀ C, (f.owner,C) ∈ r → K.In f.owner C → ∃ φ ψ vs, C.package.At asked (prior f.owner j f) φ ∧
      C.package.Acts asked j f φ vs a ψ

/-- Our frame `f` of the contract `C`, entered in the world `j` and the phase `φ`, has done `ws` and stands at `p`. -/
structure Stands (K : Lore) (asked : List Bytes) (C : Child) (j : State) (f : Frame) (φ : Phase)
    (ws : List Talk) (r : Ours) (p : Process) : Prop where
  path : K.In f.owner C → Path asked (start j f) ws p
  fair : K.In f.owner C → Fairly f.owner (C.package.rules asked f.owner) ws
  served : K.In f.owner C → C.package.Served ws
  /-- Outside of the group only this is known about the path. -/
  within : ¬ K.In f.owner C → Within p
  fit : Fit p
  owner : p.env.owner = f.owner
  code : p.env.codeAt = f.owner
  static : f.readOnly = true → p.env.readOnly = true
  mem : (f.owner,C) ∈ r
  time : blockTime p.journal = blockTime j
  good : Good K asked (· = f.owner) r p.journal

def Seen (K : Lore) (asked : List Bytes) (j : State) (r : Ours) (p : Process) (l : List Deed)
    (vs : List Talk) (x : Bool) (a : Outcome) (s : Ours) : Prop :=
  ∀ {C : Child} {f : Frame} {φ : Phase} {ws : List Talk}, C ∈ K.cs → (K.In f.owner C → Entry C.package asked f.owner j f φ ∧
      ∀ t, φ = .idle t → K.Holds C f.owner (blockTime j) t) → Stands K asked C j f φ ws r p → Honors K asked l →
      (K.In f.owner C → C.package.Served (ws ++ vs)) →
    Told K asked (· = f.owner) r (account · p.journal) vs l ∧ (∀ v ∈ vs, Spoken K.In asked r v) ∧ x = true ∧ ∃ q e left, Stands K asked C j f φ (ws ++ vs) s q ∧
      LocalCreate.step q = .halt e left ∧ a = close j q e left ∧ q.env.gas ≤ p.env.gas ∧
      Evolves K asked (· = f.owner) r p.journal s q.journal ∧ Quiet f.readOnly r p.journal q.journal

/-! #### Other code -/

section
variable {static : Bool} {w v : Chain} {l l' : List Deed}

theorem Went.trans {x : Address → Account} (a : Went K asked static w v x) {z : Chain} (b : Went K asked static v z) :
    Went K asked static w z x :=
  ⟨b.good,a.moved.trans b.moved,a.quiet.trans a.moved.kept b.quiet⟩

theorem Passed.done : Passed K asked static w [] w := by
  intro good _ _
  exact ⟨.nil,good,.refl w.ours w.state,fun _ _ _ _ => rfl⟩

/-- `l` happened first and led to `z`. -/
theorem Passed.next {z : Chain} (ether : supply w.state.ledger.balance < modulus) (honors : Honors K asked l')
    (first : Told K asked Nobody w.ours (account · w.state) [] l ∧ Went K asked static w z) (rest : Passed K asked static z l' v) :
    Told K asked Nobody w.ours (account · w.state) [] (l ++ l') ∧ Went K asked static w v := by
  have ⟨met,went⟩ := rest first.2.good (Nat.lt_of_le_of_lt first.2.moved.ether ether) honors
  exact ⟨first.1.append first.2.moved met fun _ m => m,first.2.trans went⟩

omit H in
theorem credit_alike [Hash] {x : Account} {v : Nat} (h : account a k = x.credit v) :
    k.ledger.code a = x.code ∧ k.ledger.state.current a = x.storage ∧ k.ledger.state.transient a = x.transient ∧
      x.balance ≤ k.ledger.balance a :=
  ⟨congrArg Account.code h,congrArg Account.storage h,congrArg Account.transient h,
    Nat.le_trans (Nat.le_add_right _ v) (Nat.le_of_eq (congrArg Account.balance h).symm)⟩

omit H in
theorem same_alike [Hash] (h : account a k = account a j) : k.ledger.code a = j.ledger.code a ∧
    k.ledger.state.current a = j.ledger.state.current a ∧ k.ledger.state.transient a = j.ledger.state.transient a ∧
      j.ledger.balance a ≤ k.ledger.balance a :=
  ⟨congrArg Account.code h,congrArg Account.storage h,congrArg Account.transient h,Nat.le_of_eq (congrArg Account.balance h).symm⟩

theorem Drift.went (d : Drift static w k) (good : Good K asked Nobody w.ours w.state) :
    Went K asked static w ⟨k,w.ours⟩ := by
  have ev : Evolves K asked Nobody w.ours w.state w.ours k :=
    .same (fun a C h _ => have ⟨_,e,_⟩ := d.kept a C h; have ⟨x,y,z,e⟩ := credit_alike e; ⟨x,y,z,fun _ => e⟩)
      (fun a C h => have ⟨_,e,_⟩ := d.kept a C h; (credit_alike e).1) d.warm d.codes d.ether d.time
  refine ⟨good.evolve ev good.one d.sized,ev,fun ro a C h => ?_⟩
  obtain ⟨v,e,z⟩ := d.kept a C h
  rw [e,z ro]; rfl

/-- The account that is called has what the call paid. -/
theorem Enters.funds {f : Frame} (e : Enters static w C f k) : f.value ≤ k.ledger.balance f.owner := by
  have paid := congrArg Account.balance (e.paid _ C e.ours)
  rw [ite_eq_left rfl] at paid
  change k.ledger.balance f.owner = w.state.ledger.balance f.owner + f.value at paid
  rw [paid]; exact Nat.le_add_left _ _

omit H in
/-- Before the payment the account is as it was. -/
theorem Enters.prior [Hash] {f : Frame} (e : Enters static w C f k) (h : (a,D) ∈ w.ours) : prior a k f = account a w.state := by
  unfold Sound.prior
  rw [e.paid a D h]
  by_cases own : f.owner = a
  · rw [ite_eq_left own,ite_eq_left own.symm]; simp only [Account.credit,Account.debit,Nat.add_sub_cancel]
  · rw [ite_eq_right own,ite_eq_right (Ne.symm own)]; rfl

/-- Other code has paid and enters one of our contracts. -/
theorem Enters.good {f : Frame} (e : Enters static w C f k) (good : Good K asked Nobody w.ours w.state) :
    Good K asked Nobody w.ours k (Sound.prior · k f) where
  one := good.one
  solid a D h := (good.solid a D h).keep (credit_alike (e.paid a D h)).1
  each a D h n g := by
    have ⟨known,native,phase⟩ := good.each a D h n g
    exact ⟨known,native,by rw [e.prior h,e.time]; exact phase⟩
  ticks D h := by rw [e.time]; exact good.ticks D h
  sized := e.sized
  there := good.there

/-- What happens after the payment, seen from the world before it. -/
theorem Enters.went {f : Frame} {v : Chain} (e : Enters static w C f k) (went : Went K asked f.readOnly ⟨k,w.ours⟩ v (Sound.prior · k f)) :
    Went K asked static w v := by
  have ev := went.moved
  refine ⟨went.good,⟨ev.kept,fun a D h => (ev.codes a D h).trans (credit_alike (e.paid a D h)).1,fun a D h n g => ?_,ev.new,
    e.warm.trans ev.warm,fun c h => ev.stays c (e.codes c h),Nat.le_trans ev.ether e.ether,ev.time.trans e.time⟩,fun ro a D h => ?_⟩
  · have := ev.old a D h n g
    rwa [e.prior h] at this
  · refine (went.quiet (e.static ro).1 a D h).trans ?_
    change account a k = _
    rw [e.paid a D h,(e.static ro).2,ite_self]; rfl

theorem Told.same {x y : Address → Account} (t : Told K asked but r x vs l) (same : ∀ a C, (a,C) ∈ r → x a = y a) :
    Told K asked but r y vs l := by
  refine ⟨t.fits,fun u m g => ?_,t.exact⟩
  cases t.links u m g with
  | known h => exact .known h
  | running own one p t b made inside => exact .running own one p t b made inside
  | here other mem rel => exact .here other mem (same _ _ mem ▸ rel)

theorem Passed.enter {f : Frame} {a : Outcome} (step : Enters static w C f k) (call : Answered K asked w.ours k f l a s)
    (rest : Passed K asked static (settle w s a) l' v) : Passed K asked static w (l ++ l') v := by
  intro good ether honors
  obtain ⟨met,_,_,_,went,_⟩ := call (step.good good) step.sane (fun _ _ => step.funds) honors.left
  refine Passed.next ether honors.right ⟨met.same fun _ _ => step.prior,?_⟩ rest
  unfold settle at went ⊢
  split
  next ok =>
    rw [ite_eq_left ok] at went
    exact step.went went
  · exact (Passed.done good ether fun _ m => absurd m List.not_mem_nil).2

theorem Passed.create {o : Order} (cert : Certificate K.cs) (safe : ¬ Collides H (risk K.cs) asked)
    (step : Starts K.cs static w C o) (asks : ∀ b ∈ (birthGame o (C.package.initcode C.init o)).asked H, b ∈ asked)
    (rest : Passed K asked static (founded o C w.ours (birth o (C.package.initcode C.init o))) l v) :
    Passed K asked static w (.birth C o (birth o (C.package.initcode C.init o)) :: l) v := by
  intro good ether honors
  have went := step.drift.went good
  obtain ⟨b,made,begins⟩ := (cert.creation C step.known).creates step.lawful
    (went.good.ticks C step.known) asks fun h => safe (wider (le_risk step.known) h)
  refine Passed.next (l := [_]) ether (Honors.right (l := [_]) honors) ⟨.one ?_ (fun _ => Deed.noConfusion),?_⟩ rest
  · exact ⟨⟨b,made,begins,begins.decided⟩,trivial,trivial,birth_genuine step.lawful⟩
  rw [made]
  cases begins with
  | invalid | long | short | failed => exact went
  | done k r flow logs ready =>
    refine went.trans ?_
    have ⟨others,warm,spent,time,sized⟩ := birth_world (cert.alone C step.known) step.lawful made
    have apart (a D) (h : (a,D) ∈ w.ours) : a ≠ o.me := by
      intro e
      subst e
      have fine := went.good.solid _ D h
      exact fine.code.solid (cert.code D fine.known) step.lawful.code
    have ⟨_,⟨_,_,_,args⟩,flow⟩ := Abi.create_done flow
    have new : K.From o.me C = none := Classical.byContradiction fun h => apart _ C (went.good.there _ C h) rfl
    have rests : Rests K asked o.me C k :=
      ⟨_,by rw [time]; exact K.born step.known (birth_genuine step.lawful) args flow new,ready⟩
    have stays : CodeStays o.world k := fun a h => by
      rw [(others a fun e => h (e ▸ step.lawful.code)).1]; exact h
    have ev : Evolves K asked Nobody w.ours o.world ((o.me,C) :: w.ours) k :=
      (Evolves.same (fun a D h _ => have ⟨x,y,z,e⟩ := others a (apart a D h)
          ⟨x,y,z,fun owes => Nat.le_of_eq (e fun src => step.payer D (src ▸ h) ((cert.creation D (went.good.solid a D h).known).counts owes)).symm⟩) (fun a D h => (others a (apart a D h)).1) warm stays spent time).add id step.known step.lawful.native rests
    exact ⟨went.good.evolve ev (one_add good.one apart) (sized step.drift.sized),ev,
      fun ro => by rw [step.writes] at ro; contradiction⟩

theorem Passed.undone (lost : Passed K asked static w l u') (rest : Passed K asked static w l' v) :
    Passed K asked static w (l ++ l') v := fun good ether honors =>
  have ⟨met,went⟩ := rest good ether honors.right
  ⟨(lost good ether honors.left).1.append (.refl _ _) met fun _ m => m,went⟩

end

/-! #### Our own code -/

section
variable {f : Frame} {φ : Phase} {ws vs : List Talk} {p q : Process} {l l' : List Deed} {x : Bool} {a b : Outcome} {t : Call}

omit H in
theorem enter_stays [Hash] (h : step p = .enter t) : (resume t b).env.owner = p.env.owner ∧
    (resume t b).env.codeAt = p.env.codeAt := by
  have h := (begin_entered (entered_step h)).1
  unfold dial at h
  dsimp only at h
  split at h <;> try contradiction
  simp only [invoke] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨rfl,rfl⟩

theorem top_supply (h : LocalCreate.step p = .next q) :
    supply q.journal.ledger.balance = supply p.journal.ledger.balance := by
  by_cases c : Creates p
  · obtain ⟨_,_,_,_,_,h⟩ := create_step c h
    exact (create_spares (me := p.env.owner) h).ether
  · rw [step_plain c] at h; exact supply_next h

/-- Only an address without code can get a new contract. -/
theorem raised_empty (c : Creates p) (h : LocalCreate.step p = .next q) (made : ¬ (raised p q).Fails) :
    p.journal.ledger.code (Talk.mk p (.created q)).fresh = [] := by
  obtain ⟨value,off,size,rest,_,h⟩ := create_step c h
  have zero {j : State} {left : Nat} {d : Bytes} {p' : Process} (e : LocalCreate.pushResult p' j 0 left d = .next q) :
      False := by
    cases e; exact made trivial
  unfold LocalCreate.create at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · exact (zero h).elim
  split at h
  · exact (zero h).elim
  next free => exact Decidable.not_not.mp fun e => free (.inr e)

omit H in
theorem note_plain [Hash] {v : Talk} (m : v ∈ note p q) {t : Call} {b : Outcome} : v.result ≠ .called t b := by
  unfold note at m
  split at m
  · rw [List.mem_singleton.mp m]; nofun
  split at m
  · rw [List.mem_singleton.mp m]; nofun
  · rw [List.mem_singleton.mp m]; nofun
  · cases m

theorem Stands.apart (h : Stands K asked C j f φ ws r p) {a : Address} (ne : ¬ a = f.owner) : p.env.owner ≠ a :=
  fun e => ne (e.symm.trans h.owner)

theorem Seen.halt {e : Exit} {left : Nat} (act : LocalCreate.step p = .halt e left) :
    Seen K asked j r p [] [] true (close j p e left) r := by
  intro C f φ ws _ _ here _ _
  exact ⟨.nil,fun _ m => absurd m List.not_mem_nil,rfl,p,e,left,by rw [List.append_nil]; exact here,act,rfl,Nat.le_refl _,
    .refl _ _,fun _ _ _ _ => rfl⟩

/-- This never happens: neither to a contract of the group, by its certificate, nor to others, by the
    scan of their bytes. -/
theorem Seen.lost (cert : Certificate K.cs) (act : Lost r p) : Seen K asked j r p [] [] false a s := by
  intro C f φ ws known entry here _ _
  by_cases g : K.In f.owner C
  · have front := cert.runtime C known
    have ⟨entry,_⟩ := entry g
    rcases act with bad | ⟨t,D,act,_,bad⟩
    · exact absurd bad (front.known entry (here.path g) (here.fair g) (here.served g))
    · refine absurd ?_ bad
      rcases enter_code (top_enter act) with own | same
      · have own := own.trans here.owner
        exact ((front.calls entry (here.path g) (here.fair g) (here.served g) act).1 own).1.trans own.symm
      · exact same
  · rcases act with bad | ⟨t,D,act,_,bad⟩
    · exact absurd bad (here.within g).known
    · exact absurd ((here.within g).routed act) bad

/-- What the scan of the bytes is needed for. -/
def Loose (K : Lore) : Prop := ∀ a, ∀ C ∈ K.cs, ¬ K.In a C → C.package.contained = true

theorem Stands.image (here : Stands K asked C j f φ ws r p) : C.package.Image (image p) := by
  unfold World.Execution.image
  rw [here.code]; exact (here.good.solid _ C here.mem).code

/-- One instruction leaves the other contracts alone. -/
theorem Stands.step (cert : Certificate K.cs) (loose : Loose K) (here : Stands K asked C j f φ ws r p) (act : LocalCreate.step p = .next q)
    (asks : ∀ b ∈ (moveCreate p).asked H, b ∈ asked) (served : K.In f.owner C → C.package.Served (ws ++ note p q)) :
    Stands K asked C j f φ (ws ++ note p q) r q ∧ q.env.gas ≤ p.env.gas ∧
      Evolves K asked (· = f.owner) r p.journal r q.journal ∧ Quiet f.readOnly r p.journal q.journal := by
  have solid (a D) (h : (a,D) ∈ r) : p.journal.ledger.code a ≠ [] := by
    have fine := here.good.solid a D h
    exact fine.code.solid (cert.code D fine.known)
  have ev : Evolves K asked (· = f.owner) r p.journal r q.journal :=
    .same (fun a D h ne => have ⟨x,y,z,e⟩ := same_alike (top_foreign (here.apart ne) (solid a D h) act).1; ⟨x,y,z,fun _ => e⟩)
      (fun a D h => top_code act (solid a D h)) (top_warm act) (fun _ h => by rw [top_code act h]; exact h)
      (Nat.le_of_eq (top_supply act)) (top_time act)
  have stays := top_stays act
  have path : Path asked p (note p q) q := by
    have := Path.next act asks (.here q)
    rwa [List.append_nil] at this
  refine ⟨⟨fun g => (here.path g).trans path,fun g v m t b e => ?_,served,
    fun g => (here.within g).next act,top_fit here.fit act,stays.1.trans here.owner,
    stays.2.trans here.code,fun ro => (still_next (here.static ro) act).1,here.mem,(top_time act).trans here.time,
    here.good.evolve ev here.good.one (top_sized act here.good.sized)⟩,?_,ev,fun ro a D _ => ?_⟩
  · rcases List.mem_append.mp m with m | m
    · exact here.fair g v m t b e
    · exact absurd e (note_plain m)
  · exact top_gas act
  · unfold account blockTime
    rw [(still_next (here.static ro) act).2]

theorem note_spoken {G : Group} {asked : List Bytes} {r : Ours} {v : Talk} (native : ∀ a D, (a,D) ∈ r → precompile a = false)
    (m : v ∈ note p q) : Spoken G asked r v := by
  refine ⟨fun t b e => ?_,fun _ _ e => absurd e (note_plain m)⟩
  unfold note at m
  split at m
  · rw [List.mem_singleton.mp m] at e; cases e
  split at m
  · rw [List.mem_singleton.mp m] at e; cases e
  · next came =>
    rw [List.mem_singleton.mp m] at e ⊢
    cases e
    have it := answered came
    refine ⟨it.dials,fun D m => ?_⟩
    obtain ⟨_,_,is_,_⟩ := it.answer
    have four : t.child.codeAt.val = 4 := by
      unfold Calls.builtin at is_
      split at is_
      · assumption
      · cases is_
    have same : t.child.codeAt = t.child.owner := it.own
    have := native _ D m
    rw [← same] at this
    unfold precompile at this
    simp [four] at this
  · cases m

theorem Seen.next (cert : Certificate K.cs) (loose : Loose K) (act : LocalCreate.step p = .next q)
    (asks : ∀ b ∈ (moveCreate p).asked H, b ∈ asked) (rest : Seen K asked j r q l vs x a s) :
    Seen K asked j r p l (note p q ++ vs) x a s := by
  intro C f φ ws known entry here honors served
  rw [← List.append_assoc] at served
  obtain ⟨there,less,ev,quiet⟩ := here.step cert loose act asks fun g => (served g).left
  obtain ⟨met,spoken,ok,z,e,left,fin,stop,result,cheap,ev',quiet'⟩ := rest known entry there honors served
  rw [List.append_assoc] at fin
  exact ⟨met.back ev fun _ => List.mem_append_right _,fun v m => (List.mem_append.mp m).elim (note_spoken fun a D m => (here.good.solid a D m).native) (spoken v),ok,z,e,left,fin,stop,result,Nat.le_trans cheap less,ev.trans ev',quiet.trans ev.kept quiet'⟩

/-- Our contract created one of ours. -/
theorem Seen.adopt (cert : Certificate K.cs) (loose : Loose K) (safe : ¬ Collides H (risk K.cs) asked) {D : Child} {data : Bytes} {value : Nat}
    (ours : Adopts K.cs p q D data value) (act : LocalCreate.step p = .next q)
    (asks : ∀ b ∈ (moveCreate p).asked H, b ∈ asked)
    (rest : Seen K asked j (if (raised p q).Fails then r else ((Talk.mk p (.created q)).fresh,D) :: r) q l vs x a s) :
    Seen K asked j r p (.child D data value ⟨p,.created q⟩ :: l) (note p q ++ vs) x a s := by
  intro C f φ ws known entry here honors served
  rw [← List.append_assoc] at served
  obtain ⟨there,less,ev,quiet⟩ := here.step cert loose act asks fun g => (served g).left
  obtain ⟨raises,apart,_⟩ := (cert.creation D ours.known).raises
    (fun h => safe (wider (le_risk ours.known) h)) here.fit (creator_alive ours.creates (here.code.trans here.owner.symm)) rfl ours.clean ours.odd
    ours.creates act ours.makes (here.good.ticks D ours.known) asks
  have met : (Deed.child D data value ⟨p,.created q⟩).Fits K asked :=
    ⟨⟨raises,create_leaves ours.creates act ours.makes fun zero => ours.odd (.inl zero)⟩,trivial,trivial,
      fun worked other => child_genuine ours.creates act ours.makes worked other here.fit.ether⟩
  have grown : Stands K asked C j f φ (ws ++ note p q)
        (if (raised p q).Fails then r else ((Talk.mk p (.created q)).fresh,D) :: r) q ∧
      Evolves K asked (· = f.owner) r p.journal
        (if (raised p q).Fails then r else ((Talk.mk p (.created q)).fresh,D) :: r) q.journal := by
    by_cases failed : (raised p q).Fails
    · rw [ite_eq_left failed]; exact ⟨there,ev⟩
    rw [ite_eq_right failed]
    have empty := raised_empty ours.creates act failed
    have other : ¬ (Talk.mk p (.created q)).fresh = f.owner := fun e => apart failed (here.owner.trans e.symm)
    have fresh (a E) (h : (a,E) ∈ r) : a ≠ (Talk.mk p (.created q)).fresh := by
      intro e
      have fine := here.good.solid a E h
      exact fine.code.solid (cert.code E fine.known) (e ▸ empty)
    have native : precompile (Talk.mk p (.created q)).fresh = false :=
      Bool.eq_false_iff.mpr fun h => ours.odd (.inr h)
    have rests : Rests K asked (Talk.mk p (.created q)).fresh D q.journal := by
      have same : (Talk.mk p (.created q)).reply (.create "" [] [] 0) = raised p q := rfl
      rw [same] at raises
      have made := failed
      revert raises failed
      generalize raised p q = answer
      intro raises failed
      cases raises with
      | barred | short | failed => exact absurd trivial failed
      | done r flow ready =>
        have ⟨_,⟨_,_,_,args⟩,flow⟩ := Abi.create_done flow
        have real := child_genuine ours.creates act ours.makes made (apart made) here.fit.ether
        refine ⟨_,?_,ready⟩
        rw [top_time act]
        exact K.born ours.known real args flow (Classical.byContradiction fun h => fresh _ D (here.good.there _ D h) rfl)
    have grows := ev.add other ours.known native rests
    exact ⟨⟨there.path,there.fair,there.served,there.within,there.fit,there.owner,there.code,there.static,List.mem_cons_of_mem _ there.mem,there.time,
      here.good.evolve grows (one_add here.good.one fresh) there.good.sized⟩,grows⟩
  obtain ⟨met',spoken,ok,z,e,left,fin,stop,result,cheap,ev',quiet'⟩ := rest known entry grown.1 (Honors.right (l := [_]) honors) served
  rw [List.append_assoc] at fin
  exact ⟨(Told.one (vs := []) met fun _ => Deed.noConfusion).append grown.2 (met'.back (.refl _ _) fun _ => List.mem_append_right _)
      fun _ m => (nomatch m),fun v m => (List.mem_append.mp m).elim (note_spoken fun a D m => (here.good.solid a D m).native) fun m => (spoken v m).less grown.2.kept,ok,z,e,left,fin,stop,result,Nat.le_trans cheap less,
    grown.2.trans ev',quiet.trans grown.2.kept quiet'⟩

/-- During a call our own contract is in a phase as well. -/
theorem Stands.inside (runtime : Frames C.package) (known : C ∈ K.cs)
    (entry : K.In f.owner C → Entry C.package asked f.owner j f φ ∧ ∀ t, φ = .idle t → K.Holds C f.owner (blockTime j) t)
    (here : Stands K asked C j f φ ws r p) (act : LocalCreate.step p = .enter t) :
    Good K asked Nobody r t.entry (prior · t.entry t.child) ∧ ∀ a D, (a,D) ∈ r → ¬ a = f.owner →
      account a p.journal = prior a t.entry t.child := by
  have go := top_enter act
  have time := (enter_time go).1
  have paid (a D) (_ : (a,D) ∈ r) (ne : ¬ a = f.owner) : account a p.journal = prior a t.entry t.child :=
    (enter_prior (here.apart ne) go).symm
  refine ⟨⟨here.good.one,fun a D h => (here.good.solid a D h).keep (by rw [child_code go]),fun a D h _ g => ?_,fun D h => by rw [time]; exact here.good.ticks D h,
    enter_sized go here.good.sized,here.good.there⟩,paid⟩
  by_cases mine : a = f.owner
  · subst mine
    cases here.good.one _ C D here.mem h
    have ⟨entry,past⟩ := entry g
    obtain ⟨_,χ,at_,same⟩ := runtime.calls entry (here.path g) (here.fair g) (here.served g) act
    refine ⟨known,entry.native,χ,at_,fun u e => ?_⟩
    rw [time,here.time]
    rcases same u e with same | ⟨free,s,same,shown⟩
    · exact past u same
    · exact K.during known (past s same) free (genuine rfl entry.funds entry.sane) shown
  · have ⟨known,native,phase⟩ := here.good.each a D h mine g
    exact ⟨known,native,by rw [← paid a D h mine,time]; exact phase⟩

theorem Seen.call (loose : Loose K) (runtime : ∀ C ∈ K.cs, Frames C.package) (act : LocalCreate.step p = .enter t)
    (child : Answered K asked r t.entry t.child l b r')
    (rest : Seen K asked j (settle ⟨t.entry,r⟩ r' b).ours (resume t b) l' vs x a s) :
    Seen K asked j r p (l ++ l') (⟨p,.called t b⟩ :: vs) x a s := by
  intro C f φ ws known entry here honors served
  rw [List.append_cons] at served
  have go := top_enter act
  obtain ⟨inside,paid⟩ := here.inside (runtime C known) known entry act
  have sane := here.fit.enter go
  have funds (D) (_ : (t.child.owner,D) ∈ r) : t.child.value ≤ t.entry.ledger.balance t.child.owner := by
    by_cases mine : t.child.owner = f.owner
    · by_cases g : K.In f.owner C
      · rw [mine]
        exact (((runtime C known).calls (entry g).1 (here.path g) (here.fair g) (here.served g) act).1 mine).2
      · exact enter_held go ((here.within g).plain act)
    · exact enter_apart go (here.owner ▸ mine)
  obtain ⟨met,gas,size,world,went,answers⟩ := child inside sane funds honors.left
  have ⟨before,pause⟩ := enter_time go
  -- the world after the call, whether it failed or not
  have ended (a) : account a (resume t b).journal =
      if b.exit.success then account a b.pending else account a t.suspended.journal := account_resume
  have paused (a) : account a t.suspended.journal = account a p.journal := by
    rw [(entered (entered_step go)).touch]; rfl
  have supplies := supply_enter go
  have ether : supply b.pending.ledger.balance ≤ supply t.entry.ledger.balance := by rw [world]; exact went.moved.ether
  have warm : Warmer t.entry b.pending := by rw [world]; exact went.moved.warm
  have sized : Sized b.pending := by rw [world]; exact went.good.sized
  have time : blockTime b.pending = blockTime t.entry := by rw [world]; exact went.moved.time
  have fair (g : K.In f.owner C) : Fair f.owner (C.package.rules asked f.owner) t b := by
    refine ⟨gas,size,ether,warm,by rw [world]; exact went.moved.stays,sized,fun ⟨tick,_⟩ => ?_,fun ro => ?_⟩
    · have rel := went.moved.old _ C here.mem id g
      have fine := (inside.each _ C here.mem id g).rel rfl rel
      rw [← world] at rel fine
      obtain ⟨φ,at_,_⟩ := fine.phase
      exact ⟨⟨by rw [show (account f.owner b.pending).time = _ from time]; exact tick,φ,at_⟩,rel⟩
    · rw [world]; exact went.quiet ro _ C here.mem
  have ev : Evolves K asked (· = f.owner) r p.journal (settle ⟨t.entry,r⟩ r' b).ours (resume t b).journal := by
    refine ⟨went.moved.kept,fun a D h => ?_,fun a D h ne g => ?_,fun a D h => ?_,resume_warm go warm,fun a h => ?_,?_,resume_time go time⟩
    · have := congrArg Account.code (ended a)
      refine this.trans ?_
      split
      · have := went.moved.codes a D h
        rw [← world,child_code go] at this
        exact this
      · exact congrArg Account.code (paused a)
    · rw [ended]
      split
      · have := went.moved.old a D h id g
        rw [← world] at this
        rw [paid a D h ne]; exact this
      · rw [paused]; exact Package.rel_refl
    · by_cases ok : b.exit.success = true
      · rcases went.moved.new a D h with old | ⟨_,solid,rests⟩
        · exact .inl old
        by_cases mine : a = f.owner
        · subst mine
          cases went.good.one _ C D (went.moved.kept _ here.mem) h
          exact .inl here.mem
        · refine .inr ⟨mine,solid.keep ?_,fun g => ?_⟩
          · refine (congrArg Account.code (ended a)).trans ?_
            rw [ite_eq_left ok,← world]; rfl
          have rests := rests g
          unfold Rests at rests ⊢
          rw [ended,ite_eq_left ok,resume_time go time,← before,← time]
          rwa [← world] at rests
      · unfold settle at h
        rw [ite_eq_right ok] at h
        exact .inl h
    · have same : (resume t b).journal.ledger.code a =
          (if b.exit.success then account a b.pending else account a t.suspended.journal).code := congrArg Account.code (ended a)
      rw [same]
      split
      · have := went.moved.stays a
        rw [← world,child_code go] at this
        exact this h
      · rw [congrArg Account.code (paused a)]; exact h
    · change supply (if b.exit.success then b.pending else t.suspended.journal).ledger.balance ≤ _
      split
      · exact Nat.le_trans ether (Nat.le_of_eq supplies.1)
      · exact Nat.le_of_eq supplies.2
  have there : Stands K asked C j f φ (ws ++ [⟨p,.called t b⟩]) (settle ⟨t.entry,r⟩ r' b).ours (resume t b) := by
    have ⟨own,code⟩ := enter_stays (b := b) go
    refine ⟨fun g => (here.path g).trans (.call act (.here _)),fun g v m t' b' e => ?_,fun g => (served g).left,fun g => ?_,here.fit.answer go gas ether,own.trans here.owner,
      code.trans here.code,fun ro => (still_enter (here.static ro) go).2.2.1,went.moved.kept _ here.mem,
      (resume_time go time).trans here.time,here.good.evolve ev went.good.one (resume_sized go here.good.sized sized)⟩
    · rcases List.mem_append.mp m with m | m
      · exact here.fair g v m t' b' e
      · rw [List.mem_singleton.mp m] at e
        cases e; exact fair g
    · refine (here.within g).resume act ?_
      unfold World.Execution.image
      rw [code]
      have := ev.codes _ C here.mem
      rw [← here.code] at this
      exact this
  have quiet : Quiet f.readOnly r p.journal (resume t b).journal := by
    intro ro a D h
    have ⟨static,same,_,_,_⟩ := still_enter (here.static ro) go
    rw [ended]
    split
    · have := went.quiet static a D h
      rw [← world] at this
      rw [this]
      unfold account blockTime
      rw [same]
    · exact paused a
  have told : Told K asked (· = f.owner) r (account · p.journal) (⟨p,.called t b⟩ :: vs) l := by
    refine ⟨met.fits,fun u m g => ?_,met.exact⟩
    cases met.links u m g with
    | known h => exact .known h
    | running own => exact own.elim
    | here _ mem rel =>
      by_cases mine : u.frame.owner = f.owner
      · exact .running mine (fun D h => here.good.one _ _ _ h mem) p t b List.mem_cons_self rel
      · exact .here mine mem (by rw [paid _ _ mem mine]; exact rel)
  obtain ⟨met',spoken,ok,z,e,left,fin,stop,result,cheap,ev',quiet'⟩ := rest known entry there honors.right served
  rw [List.append_assoc] at fin
  have answered : Spoken K.In asked r ⟨p,.called t b⟩ := ⟨nofun,fun _ _ e => by
    cases e; exact ⟨act,fun a D m => (inside.solid a D m).code,answers⟩⟩
  have less := (enter_gas go gas).2
  exact ⟨told.append ev (met'.back (.refl _ _) fun _ => List.mem_cons_of_mem _) (fun _ m => m),
    fun v m => (List.mem_cons.mp m).elim (· ▸ answered) fun m => (spoken v m).less ev.kept,ok,z,e,left,fin,stop,result,by omega,
    ev.trans ev',quiet.trans ev.kept quiet'⟩

/-- A frame of ours is finished. In the group its certificate says what it did. -/
theorem Answered.ours (cert : Certificate K.cs) (loose : Loose K) (safe : ¬ Collides H (risk K.cs) asked)
    (mem : (f.owner,C) ∈ r) (code : f.codeAt = f.owner) (run : Seen K asked j r (start j f) l vs x a s) :
    Answered K asked r j f (l ++ [.visit ⟨C,j,r,f,vs,x,a⟩]) a s := by
  intro good sane funds honors
  have solid := good.solid _ C mem
  -- outside of the group the phase does not matter
  obtain ⟨φ,start_⟩ : ∃ φ, K.In f.owner C → C.package.At asked (prior f.owner j f) φ ∧
      ∀ s, φ = .idle s → K.Holds C f.owner (blockTime j) s := by
    by_cases g : K.In f.owner C
    · obtain ⟨φ,h⟩ := (good.each _ C mem id g).phase; exact ⟨φ,fun _ => h⟩
    · exact ⟨.busy none,fun h => absurd h g⟩
  have entry (g : K.In f.owner C) (φ) (at_ : C.package.At asked (prior f.owner j f) φ) :
      Entry C.package asked f.owner j f φ :=
    ⟨⟨rfl,code⟩,funds C mem,solid.native,sane,good.sized,good.ticks C solid.known,at_,fun h => safe (wider (le_risk solid.known) h),
      K.From f.owner C,K.fair f.owner C,fun s rests => by
        obtain ⟨x,past⟩ := start_ g
        have ⟨t,e⟩ := x.rests rests
        exact ⟨t,K.reached (past t e),e ▸ x⟩⟩
  have within (g : ¬ K.In f.owner C) : Within (start j f) := by
    have : Coverage.alive ownOpcode 0 true (image (start j f)) = true := by
      refine C.package.contained_image (loose _ C solid.known g) ?_
      change C.package.Image (j.ledger.code f.codeAt)
      rw [code]; exact solid.code
    exact ⟨this,this⟩
  have bound (g : K.In f.owner C) := honors _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) g
  obtain ⟨met,spoken,rfl,q,e,left,fin,stop,rfl,cheap,ev,quiet⟩ := run solid.known
    (fun g => ⟨entry g φ (start_ g).1,(start_ g).2⟩)
    ⟨fun _ => .here _,fun _ _ m => absurd m List.not_mem_nil,fun _ _ m => absurd m List.not_mem_nil,within,sane.start,rfl,code,id,mem,rfl,
      ⟨good.one,good.solid,fun a D h ne g => prior_foreign (me := a) (Ne.symm ne) ▸ good.each a D h id g,good.ticks,good.sized,good.there⟩⟩ honors.left fun g => (bound g).2
  rw [List.nil_append] at fin
  have acts (g : K.In f.owner C) (φ) (at_ : C.package.At asked (prior f.owner j f) φ) :=
    (cert.runtime C solid.known).acts (entry g φ at_) (fin.path g) (fin.fair g) (fin.served g)
      (honest_of_bound cert.names (cert.peers C solid.known) cert.wire (fun a D m => (good.solid a D m).known)
        (fun v m => spoken v (Package.foreign_mem m)) ((bound g).1 φ at_)) stop
  have visit (g : K.In f.owner C) : (Deed.visit ⟨C,j,r,f,vs,true,close j q e left⟩).Fits K asked :=
    ⟨⟨rfl,⟨φ,(start_ g).1,fun s e => K.reached ((start_ g).2 s e)⟩,acts g,
      (cert.runtime C solid.known).feeds (entry g φ (start_ g).1) (fin.path g) (fin.fair g) (fin.served g)⟩,⟨φ,start_ g⟩,
      ⟨mem,fun x m => (good.solid x.1 x.2 m).known,fun x m t b e => ((spoken x m).2 t b e).2.1⟩,
      ⟨rfl,f.sender.isLt,sane.value,Nat.lt_of_le_of_lt (le_supply _ _) sane.ether,rfl,j.ledger.state.timestamp.isLt,funds C mem⟩⟩
  have told : Told K asked Nobody r (prior · j f) [] (l ++ [.visit ⟨C,j,r,f,vs,true,close j q e left⟩]) := by
    refine ⟨fun d m => (List.mem_append.mp m).elim (met.fits d) fun m g => ?_,fun u m g => ?_,
      fun u m => (List.mem_append.mp m).elim (met.exact u) fun m => by cases List.mem_singleton.mp m; rfl⟩
    · cases List.mem_singleton.mp m; exact visit g
    rcases List.mem_append.mp m with m | m
    · cases met.links u m g with
      | known h => exact .known (h.more fun _ => List.mem_append_left _)
      | here ne mem rel => exact .here id mem (prior_foreign (me := u.frame.owner) (j := j) (Ne.symm ne) ▸ rel)
      | running own one p t b made inside =>
        exact .known (.within _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (one C (own ▸ mem)) own.symm
          p t b made inside)
    · cases List.mem_singleton.mp m
      exact .here id mem Package.rel_refl
  have ⟨spare,short⟩ := top_ends fin.fit stop
  have rel (g : K.In f.owner C) :
      (C.package.rules asked f.owner).Rel (prior f.owner j f) (account f.owner (close j q e left).pending) := by
    obtain ⟨_,first,_⟩ := acts g φ (start_ g).1
    refine ⟨(first.later rfl (funds C mem) sane (prior_covered rfl (start_ g).1)).2.2.1,?_,
      (first.later rfl (funds C mem) sane (prior_covered rfl (start_ g).1)).2.2.2,fun φ at_ => ?_⟩
    · change blockTime (if e.success then q.journal else j) = blockTime j
      split
      · exact ev.time
      · rfl
    · obtain ⟨ψ,act,after⟩ := acts g φ at_
      have ⟨later,same,_⟩ := act.later rfl (funds C mem) sane (prior_covered rfl at_)
      exact ⟨ψ,after,later,fun e => by rw [same e]; exact ⟨rfl,fun _ => Nat.sub_le _ _⟩⟩
  have answers (D) (h : (f.owner,D) ∈ r) (g : K.In f.owner D) : ∃ φ ψ vs, D.package.At asked (prior f.owner j f) φ ∧
      D.package.Acts asked j f φ vs (close j q e left) ψ := by
    cases good.one _ C D mem h
    obtain ⟨ψ,act,_⟩ := acts g φ (start_ g).1
    exact ⟨φ,ψ,_,(start_ g).1,act⟩
  refine ⟨told,
    Nat.le_trans spare cheap,short,?_,?_,answers⟩
  · unfold settle close
    dsimp only
    split <;> rfl
  by_cases ok : e.success = true
  · have world : (close j q e left).pending = q.journal := ite_eq_left ok
    rw [world] at rel
    have : settle ⟨j,r⟩ s (close j q e left) = ⟨q.journal,s⟩ := by
      unfold settle; rw [ite_eq_left (show (close j q e left).exit.success = true from ok),world]
    rw [this]
    have ev' : Evolves K asked Nobody r j s q.journal (prior · j f) := by
      refine ⟨ev.kept,ev.codes,fun a D h _ g => ?_,fun a D h => ?_,ev.warm,ev.stays,ev.ether,ev.time⟩
      · by_cases mine : a = f.owner
        · subst mine
          cases good.one _ C D mem h
          exact rel g
        · have := ev.old a D h mine g
          change (D.package.rules asked a).Rel (prior a j f) _
          rwa [prior_foreign (Ne.symm mine)]
      · rcases ev.new a D h with h | ⟨_,h⟩
        · exact .inl h
        · exact .inr ⟨id,h⟩
    exact ⟨good.evolve ev' fin.good.one fin.good.sized,ev',quiet⟩
  · have : settle ⟨j,r⟩ s (close j q e left) = ⟨j,r⟩ := by
      unfold settle; rw [ite_eq_right (show ¬ (close j q e left).exit.success = true from ok)]
    rw [this]
    exact ⟨good.evolve .paid good.one good.sized,.paid,fun _ _ _ _ => rfl⟩

theorem Answered.others {w : Chain} (out : ∀ C, (f.owner,C) ∉ r) (steps : Passed K asked f.readOnly ⟨j,r⟩ l w)
    (post : a.pending = if a.exit.success = true then w.state else j) (gas : a.gasLeft ≤ f.gas)
    (size : (data a.exit).length < 2^64) : Answered K asked r j f l a w.ours := by
  intro good sane _ honors
  -- nobody of ours was paid
  have same (b C) (h : (b,C) ∈ r) : prior b j f = account b j := prior_foreign fun e => out C (e ▸ h)
  obtain ⟨met,went⟩ := steps ⟨good.one,good.solid,fun b C h n g => same b C h ▸ good.each b C h n g,good.ticks,good.sized,good.there⟩ sane.ether honors
  replace went : Went K asked f.readOnly ⟨j,r⟩ w (prior · j f) :=
    ⟨went.good,⟨went.moved.kept,went.moved.codes,fun b C h n g => (same b C h).symm ▸ went.moved.old b C h n g,went.moved.new,went.moved.warm,
      went.moved.stays,went.moved.ether,went.moved.time⟩,went.quiet⟩
  have still : Good K asked Nobody r j := good.evolve .paid good.one good.sized
  refine ⟨met.same fun b C h => (same b C h).symm,gas,size,?_,?_,fun C m => absurd m (out C)⟩ <;> unfold settle <;> split
  next ok => rfl
  next ok => rw [post,ite_eq_right ok]
  next ok => rw [post,ite_eq_left ok]; exact went
  next ok => exact ⟨still,.paid,fun _ _ _ _ => rfl⟩

end

/-! #### Together -/

variable {static : Bool} {l : List Deed} {w v : Chain}

theorem Steps.passed (cert : Certificate K.cs) (loose : Loose K) (safe : ¬ Collides H (risk K.cs) asked)
    (steps : Steps K.cs asked static w l v) : Passed K asked static w l v := by
  refine Steps.rec (motive_1 := fun j r p l vs x a s _ => Seen K asked j r p l vs x a s)
    (motive_2 := fun r j f l a s _ => Answered K asked r j f l a s)
    (motive_3 := fun static w l v _ => Passed K asked static w l v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ steps
  · exact fun act => Seen.halt act
  · exact fun act _ => Seen.lost cert act
  · exact fun act asks _ ih => Seen.next cert loose act asks ih
  · exact fun ours act asks _ ih => Seen.adopt cert loose safe ours act asks ih
  · exact fun act _ _ child rest => Seen.call loose cert.runtime act child rest
  · exact fun mem code _ ih => Answered.ours cert loose safe mem code ih
  · exact fun out _ post gas size ih => Answered.others out ih post gas size
  · exact fun _ => Passed.done
  · exact fun step _ ih good ether honors => Passed.next (l := []) ether honors
      ⟨.nil,step.went good⟩ ih
  · exact fun step _ _ call rest => Passed.enter step call rest
  · exact fun step asks _ ih => Passed.create cert safe step asks ih
  · exact fun _ _ lost rest => Passed.undone lost rest

/-- Between two transactions every contract rests. -/
structure Rested (K : Lore) (asked : List Bytes) (w : Chain) : Prop where
  one : ∀ a C D, (a,C) ∈ w.ours → (a,D) ∈ w.ours → C = D
  solid : ∀ a C, (a,C) ∈ w.ours → Settled K a C w.state
  each : ∀ a C, (a,C) ∈ w.ours → K.In a C → Rests K asked a C w.state
  there : ∀ a C, K.From a C ≠ none → (a,C) ∈ w.ours

theorem Opens.rests (cert : Certificate K.cs) (known : C ∈ K.cs) (opens : Opens K.cs w k) (h : (a,C) ∈ w.ours) (rests : Rests K asked a C w.state)
    (ages : K.Ages (blockTime w.state) (blockTime k)) : Rests K asked a C k := by
  obtain ⟨s,past,at_⟩ := rests
  exact ⟨s,K.ages past ages,at_.later (opens.code a C h) (opens.storage a C h) (opens.transient a C h)
    fun owes => opens.keeps a C h ((cert.creation C known).counts owes)⟩

/-- A history whose block times follow each other as this lore needs. -/
inductive Chronicle (K : Lore) (asked : List Bytes) : Chain → List Deed → Chain → Prop
  | done (w : Chain) : Chronicle K asked w [] w
  | next {w v u : Chain} {k : State} {l l' : List Deed} (opens : Opens K.cs w k)
      (ages : K.Ages (blockTime w.state) (blockTime k)) (steps : Steps K.cs asked false ⟨k,w.ours⟩ l v)
      (rest : Chronicle K asked v l' u) : Chronicle K asked w (l ++ l') u

theorem Chronicle.explained (cert : Certificate K.cs) (loose : Loose K)
    (safe : ¬ Collides H (risk K.cs) asked) (past : Chronicle K asked w l v) (rested : Rested K asked w)
    (honors : Honors K asked l) : (∀ d ∈ l, d.Claimed K → d.Fits K asked) ∧
      (∀ u, .visit u ∈ l → K.In u.frame.owner u.contract → u.Comes asked l) ∧ Rested K asked v ∧
      ∀ u, .visit u ∈ l → u.exact = true := by
  induction past with
  | done w => exact ⟨fun _ m => absurd m List.not_mem_nil,fun _ m => absurd m List.not_mem_nil,rested,fun _ m => absurd m List.not_mem_nil⟩
  | @next w v u k l l' opens ages steps _ ih =>
    have now (a C) (h : (a,C) ∈ w.ours) (g : K.In a C) := opens.rests cert (rested.solid a C h).known h (rested.each a C h g) ages
    have still (a C) (h : (a,C) ∈ w.ours) : Settled K a C k := (rested.solid a C h).keep (opens.code a C h)
    have good : Good K asked Nobody w.ours k := ⟨rested.one,still,fun a C h _ g =>
      (now a C h g).fine (rested.solid a C h).known (rested.solid a C h).native,opens.ticks,opens.sized,rested.there⟩
    obtain ⟨met,went⟩ := steps.passed cert loose safe good opens.ether honors.left
    have ⟨rest,links,final,whole⟩ := ih ⟨went.good.one,went.good.solid,fun a C h g => by
      rcases went.moved.new a C h with h | ⟨_,_,h⟩
      · exact (now a C h g).rel (rested.solid a C h).known (went.moved.old a C h id g)
      · exact h g,went.good.there⟩ honors.right
    refine ⟨fun d m => (List.mem_append.mp m).elim (met.fits d) (rest d),fun u m g => ?_,final,
      fun u m => (List.mem_append.mp m).elim (met.exact u) (whole u)⟩
    rcases List.mem_append.mp m with m | m
    · cases met.links u m g with
      | known h => exact h.more fun _ => List.mem_append_left _
      | running own => exact own.elim
      | here _ mem rel =>
        exact (now _ _ mem g).prior (rested.solid _ _ mem).known rel
    · exact (links u m g).more fun _ => List.mem_append_right _

/-- At the beginning there is no contract of ours. -/
theorem Rested.none (j : State) (new : ∀ a C, K.From a C = none) : Rested K asked ⟨j,[]⟩ :=
  ⟨fun _ _ _ m => absurd m List.not_mem_nil,fun _ _ m => absurd m List.not_mem_nil,fun _ _ m => absurd m List.not_mem_nil,
    fun a C h => absurd (new a C) h⟩

/-- The hashes for the entries of a state are enough to say that the storage holds it. An entry whose hash is computed
    later is empty, and its slot is too: otherwise it would be the slot of another entry. -/
theorem _root_.Hence.Core.Storage.Represents.wider {L : Layout} {before : List Bytes} {store : Nat → Nat} {state : Cell → Nat}
    (rep : Represents L before store state) (wf : L.WellFormed) (sub : ∀ b ∈ before, b ∈ asked)
    (safe : ¬ Collides H L.risk asked) : Represents L asked store state := by
  refine ⟨fun {c} valid known => ?_,fun {c} valid no => rep.fresh valid fun old => no (old.mono sub),
    fun x out => rep.rest x fun c valid old => out c valid (old.mono sub)⟩
  by_cases old : L.Asked before c
  · exact rep.read valid old
  rw [rep.fresh valid old]
  refine rep.rest _ fun d there first same => old ?_
  rw [← Layout.slot_inj wf safe there valid (first.mono sub) known same]
  exact first

theorem _root_.Hence.Core.Package.At.wider {P : Package} {before : List Bytes} {x : Account} {s : Spec.State} (h : P.At before x (.idle s))
    (wf : P.layout.WellFormed) (sub : ∀ b ∈ before, b ∈ asked) (safe : ¬ Collides H P.layout.risk asked) :
    P.At asked x (.idle s) :=
  ⟨h.code,h.fixed,h.words,h.brief,h.quiet,h.keyed,⟨h.phase.1,h.phase.2.1.wider wf sub safe,h.phase.2.2⟩,h.covered⟩

theorem Standing.since {F : Origins} (a : Address) (C : Child) (S : Spec.State → Prop) (s : Spec.State) (_ : C ∈ cs)
    (o : F a C = some S) (here : S s) : Since C.package a (F a C) s := by
  rw [o]; exact ⟨s,here,.refl⟩

/-- What is known about each contract at the beginning. -/
theorem Standing.rested {before : List Bytes} (standing : Standing K.cs K.From before w) (cert : Certificate K.cs)
    (sub : ∀ b ∈ before, b ∈ asked) (safe : ¬ Collides H (risk K.cs) asked)
    (holds : ∀ a C S s, C ∈ K.cs → K.From a C = some S → S s → K.Holds C a (blockTime w.state) s) : Rested K asked w where
  one := standing.one
  there := standing.there
  solid a C m := have ⟨_,_,_,_,at_⟩ := standing.rests a C m
    ⟨standing.known a C m,standing.native a C m,at_.code⟩
  each a C m _ := by
    obtain ⟨S,s,from_,here,at_⟩ := standing.rests a C m
    have known := standing.known a C m
    exact ⟨s,holds a C S s known from_ here,at_.wider (cert.formed C known) sub fun h => safe (wider (le_risk known) h)⟩

theorem History.plain (past : History cs asked w l v) (G : Group) (F : Origins)
    (fair : ∀ a C S, F a C = some S → ∀ s, S s → ∀ t, Onward C.package a s t → ∀ l ∈ C.package.limits, l.Holds t) :
    Chronicle (.plain cs G F fair) asked w l v := by
  induction past with
  | done w => exact .done w
  | next opens steps _ ih => exact .next opens trivial steps ih

omit H in
/-- A contract that needs nobody asks for nothing. -/
theorem _root_.Hence.Core.Package.bound_alone {P : Package} (none_ : P.Unaided) {G : Group} {r : Ours} (q : Spec.Request)
    (x : Spec.Reply) : P.bound G r q x := by
  unfold Package.bound
  split
  · intro p look; rw [none_.1] at look; cases look
  · intro h; rw [none_.2.1] at h; cases h
  · trivial

omit H in
/-- The group together with all contracts that need nobody. -/
def Group.wide (G : Group) : Group := fun a C => G a C ∨ C.package.Unaided

theorem Closed.wide {G : Group} (h : Closed asked l G) : Closed asked l G.wide := by
  intro v m g
  rcases g with g | free
  · refine ⟨fun φ at_ => ((h v m g).1 φ at_).mono fun q r => ?_,(h v m g).2⟩
    unfold Package.bound
    split
    · intro says p look
      obtain ⟨a,D,same,mem,inside,name⟩ := says p look
      exact ⟨a,D,same,mem,.inl inside,name⟩
    · exact id
    · exact id
  · exact ⟨fun _ _ => .always fun q r => Package.bound_alone free q r,.none free.2.2 _⟩

omit H in
theorem Certificate.loose {cs : List Child} (cert : Certificate cs) {K : Lore} (same : K.cs = cs) {G : Group}
    (group : K.In = G.wide) : Loose K := by
  intro a C m out
  rw [group] at out
  exact (cert.contained C (same ▸ m)).resolve_left fun h => out (.inr h)

/-- Every history is explained, if no two of the hashed inputs collide. -/
theorem Certificate.exact (cert : Certificate cs) {before : List Bytes} {F : Origins} {v : Chain}
    (standing : Standing cs F before v) (sub : ∀ b ∈ before, b ∈ asked)
    (past : History cs asked v l w) (safe : ¬ Collides H (risk cs) asked) : Explained asked l w F := by
  have all (G : Group) (h : Closed asked l G) :=
    (past.plain G.wide F standing.limits).explained (K := .plain cs G.wide F standing.limits) cert (cert.loose rfl rfl) safe
      (standing.rested (K := .plain cs G.wide F standing.limits) cert sub safe Standing.since) h.wide
  refine ⟨fun d m plain => ?_,fun G h v m g => ((all G h).1 _ m (.inl g)).meets,
    fun G h a C m g => (all G h).2.2.1.each a C m (.inl g)⟩
  refine ((all (fun _ _ => False) fun _ _ g => g.elim).1 d m ?_).meets
  cases d with
  | visit v => exact absurd rfl (plain v)
  | birth | child => trivial

theorem Onward.trans {P : Package} {me : Address} {s t u : Spec.State} (x : Onward P me s t) (y : Onward P me t u) :
    Onward P me s u := by
  induction y with
  | refl => exact x
  | later _ moves ih => exact .later ih moves
  | during _ free real shown ih => exact .during ih free real shown

theorem Since.onward {P : Package} {me : Address} {o : Origin} {s t : Spec.State} (h : Since P me o s) (on : Onward P me s t) :
    Since P me o t := by
  induction on with
  | refl => exact h
  | later _ moves ih => exact ih.later moves
  | during _ free real shown ih => exact ih.during free real shown

open Classical in
/-- What is known about the contracts of `w` if each of them came from `F`. -/
noncomputable def Origins.next (F : Origins) (asked : List Bytes) (w : Chain) : Origins := fun a C =>
  if (a,C) ∈ w.ours then some fun s => Since C.package a (F a C) s ∧ C.package.At asked (account a w.state) (.idle s) else Option.none

/-- Every world that a history reaches is a beginning for the next history, so the conditions of `Standing` can be met.
    For a contract that has followed its specification since its creation they are true at every block. -/
theorem Certificate.standing (cert : Certificate cs) {before : List Bytes} {F : Origins} {v : Chain}
    (standing : Standing cs F before v) (sub : ∀ b ∈ before, b ∈ asked) (past : History cs asked v l w)
    (safe : ¬ Collides H (risk cs) asked) (closed : Closed asked l fun _ _ => True)
    (limits : ∀ C ∈ cs, ∀ me o, (∀ S, o = some S → ∀ s, S s → ∀ t, Onward C.package me s t → ∀ x ∈ C.package.limits, x.Holds t) →
      ∀ s, Since C.package me o s → ∀ x ∈ C.package.limits, x.Holds s) : Standing cs (F.next asked w) asked w := by
  let K := Lore.plain cs (Group.wide fun _ _ => True) F standing.limits
  have ⟨_,_,rested,_⟩ := (past.plain _ F standing.limits).explained (K := K) cert (cert.loose rfl rfl) safe
    (standing.rested (K := K) cert sub safe Standing.since) closed.wide
  have here {a C S} (e : F.next asked w a C = some S) : (a,C) ∈ w.ours ∧
      S = fun s => Since C.package a (F a C) s ∧ C.package.At asked (account a w.state) (.idle s) := by
    unfold Origins.next at e
    split at e
    · next m => exact ⟨m,(Option.some.inj e).symm⟩
    · cases e
  refine ⟨fun a C m => (rested.solid a C m).known,rested.one,fun a C m => (rested.solid a C m).native,fun a C m => ?_,
    fun a C some_ => ?_,fun a C S e s h t on => ?_⟩
  · obtain ⟨s,reached,at_⟩ := rested.each a C m (.inl trivial)
    exact ⟨_,s,if_pos m,⟨reached,at_⟩,at_⟩
  · exact Classical.byContradiction fun no => some_ (if_neg no)
  · obtain ⟨m,rfl⟩ := here e
    exact limits C (rested.solid a C m).known a (F a C) (standing.limits a C) t (h.1.onward on)

/-- Two contracts are enough for a claim: `a` belongs to the package `C`, and its callee `f` to
    the package `D`, which needs nobody itself. Each was created in the history or was there when it began. Nothing is
    asked about any other contract of the history. Another one from the package `C` may have a callee that lies. -/
theorem Explained.pair {F : Origins} (h : Explained asked l w F) {a f : Address} {C D : Child} (free : D.package.Unaided)
    (bound : ∀ v, .visit v ∈ l → v.frame.owner = a → v.contract = C →
      v.Bound asked fun x E => x = a ∧ E = C ∨ x = f ∧ E = D) :
    (∀ v, .visit v ∈ l → v.frame.owner = a → v.contract = C → v.Meets asked F) ∧
    ((a,C) ∈ w.ours → ∃ s, Since C.package a (F a C) s ∧ C.package.At asked (account a w.state) (.idle s)) := by
  have closed : Closed asked l fun x E => x = a ∧ E = C ∨ x = f ∧ E = D := by
    intro v m g
    rcases g with ⟨x,y⟩ | ⟨_,y⟩
    · exact bound v m x y
    · exact ⟨fun φ _ => .always fun q r => Package.bound_alone (y ▸ free) q r,.none (y ▸ free).2.2 _⟩
  exact ⟨fun v m x y => h.visits _ closed v m (.inl ⟨x,y⟩),fun m => h.now _ closed a C m (.inl ⟨rfl,rfl⟩)⟩

/-- Every visit to a contract of a closed group finds it at rest or in a call that is in the log. In
    the second case the state now follows from the state in the call by the
    methods that were open. `Visit.Meets` of the calling visit says which. -/
theorem Certificate.nested (cert : Certificate cs) {before : List Bytes} {F : Origins} {v : Chain}
    (standing : Standing cs F before v) (sub : ∀ b ∈ before, b ∈ asked)
    (past : History cs asked v l w) (safe : ¬ Collides H (risk cs) asked) {G : Group} (closed : Closed asked l G)
    {u : Visit} (mem : .visit u ∈ l) (inside : G u.frame.owner u.contract) :
    (∃ s, u.contract.package.At asked (prior u.frame.owner u.world u.frame) (.idle s)) ∨
    ∃ v p t b, .visit v ∈ l ∧ v.contract = u.contract ∧ v.frame.owner = u.frame.owner ∧
      ⟨p,.called t b⟩ ∈ v.talks ∧ ∀ φ, u.contract.package.At asked (prior u.frame.owner t.entry t.child) φ →
        ∃ ψ, u.contract.package.At asked (prior u.frame.owner u.world u.frame) ψ ∧
          u.contract.package.Later u.frame.owner (blockTime t.entry) φ ψ := by
  have ⟨_,links,_⟩ := (past.plain G.wide F standing.limits).explained (K := .plain cs G.wide F standing.limits) cert
    (cert.loose rfl rfl) safe (standing.rested (K := .plain cs G.wide F standing.limits) cert sub safe Standing.since) closed.wide
  cases links u mem (.inl inside) with
  | rests s at_ => exact .inl ⟨s,at_⟩
  | within v there contract owner p t b made inside =>
    refine .inr ⟨v,p,t,b,there,contract,owner,made,fun φ at_ => ?_⟩
    have ⟨ψ,after,later,_⟩ := inside.2.2.2 φ at_
    exact ⟨ψ,after,later⟩

end
end Open
end Hence.Core
