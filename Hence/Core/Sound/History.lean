import Hence.Core.Sound.Warm
import Hence.Core.Sound.Still

/-! Every history is explained.

The proof follows the rules of `History`. Between two rules each of our
contracts is in a phase of its specification, whoever ran in between. Our own
code is not at a phase while it runs, so its frame is followed as a `Path`, to
which the certificate of its runtime applies at the end. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

section
variable {P : Package} [Hash] {asked : List Bytes} {me : Address} {now : Nat}

/-- A phase is a matter of the code and of the storage alone. -/
theorem Package.At.like {x y : Account} {φ : Phase} (h : P.At asked x φ) (code : y.code = x.code)
    (storage : y.storage = x.storage) (transient : y.transient = x.transient) : P.At asked y φ := by
  obtain ⟨xc,xs,xt,_,_⟩ := x
  obtain ⟨yc,ys,yt,_,_⟩ := y
  cases code
  cases storage
  cases transient
  exact ⟨h.code,h.words,h.brief,h.phase⟩

theorem Package.like_rel {x y : Account} (code : y.code = x.code) (storage : y.storage = x.storage)
    (transient : y.transient = x.transient) (time : y.time = x.time) : (P.rules asked me).Rel x y :=
  ⟨transient,time,fun φ h => ⟨φ,h.like code storage transient,.refl φ,fun _ => storage⟩⟩

theorem Package.rel_trans {x y z : Account} : (P.rules asked me).Rel x y → (P.rules asked me).Rel y z →
    (P.rules asked me).Rel x z := fun ⟨e,t,one⟩ ⟨g,u,two⟩ => ⟨g.trans e,u.trans t,fun φ h => by
  obtain ⟨ψ,hψ,a,x⟩ := one φ h
  obtain ⟨χ,hχ,b,y⟩ := two ψ hψ
  refine ⟨χ,hχ,a.trans (t ▸ b),fun z => ?_⟩
  subst z
  cases a
  exact (y rfl).trans (x rfl)⟩

end

namespace Open

/- The address is a concrete Keccak hash. Nothing here depends on its value. -/
attribute [local irreducible] EVM.Create.address

section
variable [H : Hash] {cs : List Child} {asked : List Bytes}

omit H in
theorem le_width {cs : List Child} {C : Child} (mem : C ∈ cs) : C.package.layout.fieldBits ≤ width cs := by
  induction cs with
  | nil => cases mem
  | cons D cs ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

omit H in
theorem wider {H : Hash} {m n : Nat} (le : m ≤ n) (h : Collides H m asked) : Collides H n asked := by
  obtain ⟨p,hp,q,hq,ne,same⟩ := h
  refine ⟨p,hp,q,hq,ne,?_⟩
  unfold root at same ⊢
  rw [← Nat.add_sub_cancel' le,Nat.shiftRight_add,Nat.shiftRight_add,same]

theorem Path.trans {p q r : Process} {vs ws : List Talk} (a : Path asked p vs q) (b : Path asked q ws r) :
    Path asked p (vs ++ ws) r := by
  induction a with
  | here => exact b
  | next act asks _ ih => rw [List.append_assoc]; exact .next act asks (ih b)
  | call act _ ih => exact .call act (ih b)

/-! ### All our contracts at once -/

/-- What is known about a contract that rests, at a block time. `Reached` is
    one choice. A property that needs increasing block times is another. -/
structure Lore where
  cs : List Child
  Holds : Child → Address → Nat → Spec.State → Prop
  /-- The block times that may follow each other. -/
  Ages : Nat → Nat → Prop
  reached : ∀ {C a now s}, Holds C a now s → Reached C.package a s
  born : ∀ {C : Child} {a now} {c : Spec.Ctx} {args : List Nat} {r : Spec.Outcome}, C ∈ cs → Genuine a now c →
    Spec.accepts C.package.spec.creation.inputs args = true →
    (C.package.spec.create c args).Permits [] (.success r) → Holds C a now r.state
  later : ∀ {C : Child} {a now s t}, C ∈ cs → Holds C a now s → C.package.Moves a now none s t → Holds C a now t
  ages : ∀ {C a now next s}, Holds C a now s → Ages now next → Holds C a next s

/-- What `Guarantee` says. -/
def Lore.plain (cs : List Child) : Lore where
  cs := cs
  Holds C a _ s := Reached C.package a s
  Ages _ _ := True
  reached := id
  born _ real args flow := .born real args flow
  later _ := .later
  ages h _ := h

/-- A contract of ours that rested when a visit began was in a state with this lore. -/
def Deed.Held [Hash] (K : Lore) (asked : List Bytes) : Deed → Prop
  | .visit v => ∃ φ, v.contract.package.At asked (account v.frame.owner v.world) φ ∧
      ∀ s, φ = .idle s → K.Holds v.contract v.frame.owner (blockTime v.world) s
  | _ => True

structure Deed.Fits [Hash] (K : Lore) (asked : List Bytes) (d : Deed) : Prop where
  meets : d.Meets asked
  held : d.Held K asked

/-- The contract rests, in a state about which this is known. -/
def Rests (K : Lore) (asked : List Bytes) (a : Address) (C : Child) (j : State) : Prop :=
  ∃ s, K.Holds C a (blockTime j) s ∧ C.package.At asked (account a j) (.idle s)

structure Fine (K : Lore) (asked : List Bytes) (a : Address) (C : Child) (j : State) : Prop where
  known : C ∈ K.cs
  native : precompile a = false
  phase : ∃ φ, C.package.At asked (account a j) φ ∧ ∀ s, φ = .idle s → K.Holds C a (blockTime j) s

/-- What holds in every world of a history. While our code runs, its own
    account `but` is left out. -/
structure Good (K : Lore) (asked : List Bytes) (but : Address → Prop) (r : Ours) (j : State) : Prop where
  one : ∀ a C D, (a,C) ∈ r → (a,D) ∈ r → C = D
  each : ∀ a C, (a,C) ∈ r → ¬ but a → Fine K asked a C j
  ticks : ∀ C ∈ K.cs, C.package.Ticks (blockTime j)
  sized : Sized j

/-- How a world becomes another one within a transaction. -/
structure Evolves (K : Lore) (asked : List Bytes) (but : Address → Prop) (r : Ours) (j : State)
    (s : Ours) (k : State) : Prop where
  kept : ∀ x ∈ r, x ∈ s
  old : ∀ a C, (a,C) ∈ r → ¬ but a → (C.package.rules asked a).Rel (account a j) (account a k)
  new : ∀ a C, (a,C) ∈ s → (a,C) ∈ r ∨ ¬ but a ∧ C ∈ K.cs ∧ precompile a = false ∧ Rests K asked a C k
  warm : Warmer j k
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
  obtain ⟨ψ,after,later,_⟩ := rel.2.2 _ at_
  cases later with
  | idle moves =>
    have same : blockTime k = blockTime j := rel.2.1
    exact ⟨_,same ▸ K.later known past moves,after⟩

theorem Fine.rel (h : Fine K asked a C j) (rel : (C.package.rules asked a).Rel (account a j) (account a k)) :
    Fine K asked a C k := by
  obtain ⟨φ,at_,past⟩ := h.phase
  obtain ⟨ψ,after,later,_⟩ := rel.2.2 _ at_
  refine ⟨h.known,h.native,ψ,after,fun t e => ?_⟩
  subst e
  cases later with
  | idle moves =>
    have same : blockTime k = blockTime j := rel.2.1
    exact same ▸ K.later h.known (past _ rfl) moves

theorem Rests.fine (h : Rests K asked a C j) (known : C ∈ K.cs) (native : precompile a = false) : Fine K asked a C j := by
  obtain ⟨s,past,at_⟩ := h
  exact ⟨known,native,_,at_,fun t e => by cases e; exact past⟩

theorem Fine.code (h : Fine K asked a C j) : j.ledger.code a = C.package.runtime := by
  obtain ⟨φ,at_,_⟩ := h.phase
  exact at_.code

theorem Evolves.refl (r : Ours) (j : State) : Evolves K asked but r j r j :=
  ⟨fun _ h => h,fun _ _ _ _ => Package.like_rel rfl rfl rfl rfl,fun _ _ h => .inl h,.refl j,Nat.le_refl _,rfl⟩

theorem Evolves.trans (a : Evolves K asked but r i s j) (b : Evolves K asked but s j u k) :
    Evolves K asked but r i u k := by
  refine ⟨fun x h => b.kept x (a.kept x h),fun x C h n => Package.rel_trans (a.old x C h n) (b.old x C (a.kept _ h) n),
    fun x C h => ?_,a.warm.trans b.warm,Nat.le_trans b.ether a.ether,b.time.trans a.time⟩
  rcases b.new x C h with h | h
  · rcases a.new x C h with h' | ⟨n,known,native,rests⟩
    · exact .inl h'
    · exact .inr ⟨n,known,native,rests.rel known (b.old x C h n)⟩
  · exact .inr h

theorem Good.evolve (good : Good K asked but r j) (ev : Evolves K asked but r j s k)
    (one : ∀ a C D, (a,C) ∈ s → (a,D) ∈ s → C = D) (sized : Sized k) : Good K asked but s k := by
  refine ⟨one,fun a C h n => ?_,fun C h => by rw [ev.time]; exact good.ticks C h,sized⟩
  rcases ev.new a C h with h | ⟨_,known,native,rests⟩
  · exact (good.each a C h n).rel (ev.old a C h n)
  · exact rests.fine known native

/-- Nothing about our accounts changed except their ether. -/
theorem Evolves.same (alike : ∀ a C, (a,C) ∈ r → ¬ but a → k.ledger.code a = j.ledger.code a ∧
      k.ledger.state.current a = j.ledger.state.current a ∧ k.ledger.state.transient a = j.ledger.state.transient a)
    (warm : Warmer j k) (ether : supply k.ledger.balance ≤ supply j.ledger.balance) (time : blockTime k = blockTime j) :
    Evolves K asked but r j r k :=
  ⟨fun _ h => h,fun a C h n => have ⟨x,y,z⟩ := alike a C h n; Package.like_rel x y z time,
    fun _ _ h => .inl h,warm,ether,time⟩

/-- A new contract appears. -/
theorem Evolves.add {n : Address} {D : Child} (ev : Evolves K asked but r j r k) (other : ¬ but n) (known : D ∈ K.cs)
    (native : precompile n = false) (rests : Rests K asked n D k) : Evolves K asked but r j ((n,D) :: r) k := by
  refine ⟨fun _ h => List.mem_cons_of_mem _ h,ev.old,fun a E h => ?_,ev.warm,ev.ether,ev.time⟩
  rcases List.mem_cons.mp h with e | h
  · cases e; exact .inr ⟨other,known,native,rests⟩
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
    Nat.lt_of_le_of_lt (le_supply _ _) all,?_,o.world.ledger.state.timestamp.isLt⟩
  change (o.world.ledger.transfer o.sender o.me o.value).state.timestamp.val = _
  rw [(transfer_only ..).1]; rfl

/-- The same for a constructor that our code runs. -/
theorem child_genuine {p q : Process} {value : Nat} {c : Bytes} (made : Creates p) (act : LocalCreate.step p = .next q)
    (makes : (Talk.mk p (.created q)).makes = some (value,c)) (worked : raised p q ≠ .failed)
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
    · cases go; exact absurd rfl worked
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
    p.journal.ledger.state.timestamp.isLt⟩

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
    (args : Spec.accepts C.package.spec.creation.inputs o.args = true)
    (made : birth o (C.package.initcode C.init o) = some (.created k)) :
    (∀ a, a ≠ o.me → k.ledger.code a = o.world.ledger.code a ∧
      k.ledger.state.current a = o.world.ledger.state.current a ∧
      k.ledger.state.transient a = o.world.ledger.state.transient a) ∧
    Warmer o.world k ∧ supply k.ledger.balance ≤ supply o.world.ledger.balance ∧
    blockTime k = blockTime o.world ∧ (Sized o.world → Sized k) := by
  generalize code : C.package.initcode C.init o = c at made
  unfold birth at made
  split at made
  · cases made
  next fits =>
  have straight := alone lawful args (by rw [code]; omega) ((o.frame c).gas+1)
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
      refine ⟨?_,(congrArg Account.storage this).trans ?_,(congrArg Account.transient this).trans ?_⟩
      · change (if a = o.me then _ else j.ledger.code a) = _
        rw [ite_eq_right ne,same.code]
        change (if a = o.me then _ else (o.world.ledger.transfer o.sender o.me o.value).code a) = _
        rw [ite_eq_right ne,codes]
      · change (o.world.ledger.transfer o.sender o.me o.value).state.current a = _
        rw [state]
      · change (o.world.ledger.transfer o.sender o.me o.value).state.transient a = _
        rw [state]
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
  (u.contract.package.rules asked u.frame.owner).Rel (account u.frame.owner t.entry) (account u.frame.owner u.world)

/-- A visit finds the contract at rest, or in a call that another visit made. -/
inductive Visit.Comes (asked : List Bytes) (l : List Deed) (u : Visit) : Prop
  | rests (s : Spec.State) (at_ : u.contract.package.At asked (account u.frame.owner u.world) (.idle s))
  | within (v : Visit) (mem : .visit v ∈ l) (contract : v.contract = u.contract) (owner : v.frame.owner = u.frame.owner)
      (p : Process) (t : Call) (b : Outcome) (made : ⟨p,.called t b⟩ ∈ v.talks) (inside : u.Inside asked t)

/-- The same for a part of the log that begins with the contracts `r` in the
    world `j`. `vs` are the talks of the running frame, which is not in the log yet. -/
inductive Link (asked : List Bytes) (but : Address → Prop) (r : Ours) (j : State) (vs : List Talk) (l : List Deed)
    (u : Visit) : Prop
  | known (h : u.Comes asked l)
  | here (other : ¬ but u.frame.owner) (mem : (u.frame.owner,u.contract) ∈ r)
      (rel : (u.contract.package.rules asked u.frame.owner).Rel (account u.frame.owner j) (account u.frame.owner u.world))
  | running (own : but u.frame.owner) (one : ∀ D, (u.frame.owner,D) ∈ r → D = u.contract)
      (p : Process) (t : Call) (b : Outcome) (made : ⟨p,.called t b⟩ ∈ vs) (inside : u.Inside asked t)

/-- What is claimed about a part of the log. -/
structure Told (K : Lore) (asked : List Bytes) (but : Address → Prop) (r : Ours) (j : State) (vs : List Talk)
    (l : List Deed) : Prop where
  fits : ∀ d ∈ l, d.Fits K asked
  links : ∀ u, .visit u ∈ l → Link asked but r j vs l u

section
variable {vs ws : List Talk} {l l' : List Deed} {u : Visit}

theorem Visit.Comes.more (h : u.Comes asked l) (sub : ∀ d ∈ l, d ∈ l') : u.Comes asked l' := by
  cases h with
  | rests s at_ => exact .rests s at_
  | within v mem contract owner p t b made inside => exact .within v (sub _ mem) contract owner p t b made inside

theorem Link.more (h : Link asked but r j vs l u) (sub : ∀ d ∈ l, d ∈ l') (tail : ∀ v ∈ vs, v ∈ ws) :
    Link asked but r j ws l' u := by
  cases h with
  | known h => exact .known (h.more sub)
  | here other mem rel => exact .here other mem rel
  | running own one p t b made inside => exact .running own one p t b (tail _ made) inside

theorem Link.back (h : Link asked but s k vs l u) (ev : Evolves K asked but r j s k) : Link asked but r j vs l u := by
  cases h with
  | known h => exact .known h
  | here other mem rel =>
    rcases ev.new _ _ mem with old | ⟨_,known,_,rests⟩
    · exact .here other old (Package.rel_trans (ev.old _ _ old other) rel)
    · obtain ⟨t,_,at_⟩ := rests.rel known rel
      exact .known (.rests t at_)
  | running own one p t b made inside => exact .running own (fun D m => one D (ev.kept _ m)) p t b made inside

theorem Told.nil : Told K asked but r j vs [] := ⟨fun _ m => absurd m List.not_mem_nil,fun _ m => absurd m List.not_mem_nil⟩

theorem Told.append (x : Told K asked but r j vs l) (ev : Evolves K asked but r j s k)
    (y : Told K asked but s k ws l') (left : ∀ v ∈ vs, v ∈ ws) : Told K asked but r j ws (l ++ l') :=
  ⟨fun d m => (List.mem_append.mp m).elim (x.fits d) (y.fits d),fun u m => (List.mem_append.mp m).elim
    (fun m => (x.links u m).more (fun _ => List.mem_append_left _) left)
    (fun m => ((y.links u m).back ev).more (fun _ => List.mem_append_right _) fun _ m => m)⟩

theorem Told.back (x : Told K asked but s k vs l) (ev : Evolves K asked but r j s k) (tail : ∀ v ∈ vs, v ∈ ws) :
    Told K asked but r j ws l := ⟨x.fits,fun u m => ((x.links u m).back ev).more (fun _ m => m) tail⟩

/-- A deed that is no visit. -/
theorem Told.one {d : Deed} (fits : d.Fits K asked) (plain : ∀ u, d ≠ .visit u) : Told K asked but r j vs [d] :=
  ⟨fun _ m => List.mem_singleton.mp m ▸ fits,fun u m => absurd (List.mem_singleton.mp m).symm (plain u)⟩

end

/-! ### The induction

One statement for each kind of code. `Seen` is about our own frame from any of
its instructions on, `Answered` about a call, `Passed` about other code. -/

/-- A step of the world, as the caller sees it. -/
structure Went (K : Lore) (asked : List Bytes) (static : Bool) (w v : Chain) : Prop where
  good : Good K asked Nobody v.ours v.state
  moved : Evolves K asked Nobody w.ours w.state v.ours v.state
  quiet : Quiet static w.ours w.state v.state

def Passed (K : Lore) (asked : List Bytes) (static : Bool) (w : Chain) (l : List Deed) (v : Chain) : Prop :=
  Good K asked Nobody w.ours w.state → supply w.state.ledger.balance < modulus →
    Told K asked Nobody w.ours w.state [] l ∧ Went K asked static w v

def Answered (K : Lore) (asked : List Bytes) (r : Ours) (j : State) (f : Frame) (l : List Deed)
    (a : Outcome) (s : Ours) : Prop :=
  Good K asked Nobody r j → Sane j f →
    Told K asked Nobody r j [] l ∧ a.gasLeft ≤ f.gas ∧ (data a.exit).length < modulus ∧
    a.pending = (settle ⟨j,r⟩ s a).state ∧ Went K asked f.readOnly ⟨j,r⟩ (settle ⟨j,r⟩ s a)

/-- Our frame `f` of the contract `C`, entered in the world `j` and the phase `φ`, has done `ws` and stands at `p`. -/
structure Stands (K : Lore) (asked : List Bytes) (C : Child) (j : State) (f : Frame) (φ : Phase)
    (ws : List Talk) (r : Ours) (p : Process) : Prop where
  path : Path asked (start j f) ws p
  fair : Fairly f.owner (C.package.rules asked f.owner) ws
  fit : Fit p
  owner : p.env.owner = f.owner
  code : p.env.codeAt = f.owner
  static : f.readOnly = true → p.env.readOnly = true
  mem : (f.owner,C) ∈ r
  time : blockTime p.journal = blockTime j
  good : Good K asked (· = f.owner) r p.journal

def Seen (K : Lore) (asked : List Bytes) (j : State) (r : Ours) (p : Process) (l : List Deed)
    (vs : List Talk) (x : Bool) (a : Outcome) (s : Ours) : Prop :=
  ∀ {C : Child} {f : Frame} {φ : Phase} {ws : List Talk}, C ∈ K.cs → Entry C.package asked f.owner j f φ →
    (∀ t, φ = .idle t → K.Holds C f.owner (blockTime j) t) → Stands K asked C j f φ ws r p →
    Told K asked (· = f.owner) r p.journal vs l ∧ x = true ∧ ∃ q e left, Stands K asked C j f φ (ws ++ vs) s q ∧
      LocalCreate.step q = .halt e left ∧ a = close j q e left ∧ q.env.gas ≤ p.env.gas ∧
      Evolves K asked (· = f.owner) r p.journal s q.journal ∧ Quiet f.readOnly r p.journal q.journal

/-! #### Other code -/

section
variable {static : Bool} {w v : Chain} {l l' : List Deed}

theorem Went.trans (a : Went K asked static w v) {z : Chain} (b : Went K asked static v z) :
    Went K asked static w z :=
  ⟨b.good,a.moved.trans b.moved,a.quiet.trans a.moved.kept b.quiet⟩

theorem Passed.done : Passed K asked static w [] w := by
  intro good _
  exact ⟨.nil,good,.refl w.ours w.state,fun _ _ _ _ => rfl⟩

/-- `l` happened first and led to `z`. -/
theorem Passed.next {z : Chain} (ether : supply w.state.ledger.balance < modulus)
    (first : Told K asked Nobody w.ours w.state [] l ∧ Went K asked static w z) (rest : Passed K asked static z l' v) :
    Told K asked Nobody w.ours w.state [] (l ++ l') ∧ Went K asked static w v := by
  have ⟨met,went⟩ := rest first.2.good (Nat.lt_of_le_of_lt first.2.moved.ether ether)
  exact ⟨first.1.append first.2.moved met fun _ m => m,first.2.trans went⟩

omit H in
theorem credit_alike [Hash] {x : Account} {v : Nat} (h : account a k = x.credit v) :
    k.ledger.code a = x.code ∧ k.ledger.state.current a = x.storage ∧ k.ledger.state.transient a = x.transient :=
  ⟨congrArg Account.code h,congrArg Account.storage h,congrArg Account.transient h⟩

omit H in
theorem same_alike [Hash] (h : account a k = account a j) : k.ledger.code a = j.ledger.code a ∧
    k.ledger.state.current a = j.ledger.state.current a ∧ k.ledger.state.transient a = j.ledger.state.transient a :=
  ⟨congrArg Account.code h,congrArg Account.storage h,congrArg Account.transient h⟩

theorem Drift.went (d : Drift static w k) (good : Good K asked Nobody w.ours w.state) :
    Went K asked static w ⟨k,w.ours⟩ := by
  have ev : Evolves K asked Nobody w.ours w.state w.ours k :=
    .same (fun a C h _ => have ⟨_,e,_⟩ := d.kept a C h; credit_alike e) d.warm d.ether d.time
  refine ⟨good.evolve ev good.one d.sized,ev,fun ro a C h => ?_⟩
  obtain ⟨v,e,z⟩ := d.kept a C h
  rw [e,z ro]; rfl

theorem Enters.went {f : Frame} (e : Enters static w C f k) (good : Good K asked Nobody w.ours w.state) :
    Went K asked static w ⟨k,w.ours⟩ := by
  have ev : Evolves K asked Nobody w.ours w.state w.ours k :=
    .same (fun a C h _ => credit_alike (e.paid a C h)) e.warm e.ether e.time
  refine ⟨good.evolve ev good.one e.sized,ev,fun ro a C h => ?_⟩
  rw [e.paid a C h,(e.static ro).2,ite_self]; rfl

theorem Passed.enter {f : Frame} {a : Outcome} (step : Enters static w C f k) (call : Answered K asked w.ours k f l a s)
    (rest : Passed K asked static (settle w s a) l' v) : Passed K asked static w (l ++ l') v := by
  intro good ether
  have into := step.went good
  obtain ⟨met,_,_,_,went⟩ := call into.good step.sane
  refine Passed.next ether ⟨met.back into.moved fun _ m => m,?_⟩ rest
  unfold settle at went ⊢
  split
  next ok =>
    rw [ite_eq_left ok] at went
    exact into.trans ⟨went.good,went.moved,fun ro => went.quiet (step.static ro).1⟩
  · exact (Passed.done good ether).2

theorem Passed.create {o : Order} (cert : Certificate K.cs) (safe : ¬ Collides H (width K.cs) asked)
    (step : Starts K.cs static w C o) (asks : ∀ b ∈ (birthGame o (C.package.initcode C.init o)).asked H, b ∈ asked)
    (rest : Passed K asked static (founded o C w.ours (birth o (C.package.initcode C.init o))) l v) :
    Passed K asked static w (.birth C o (birth o (C.package.initcode C.init o)) :: l) v := by
  intro good ether
  have went := step.drift.went good
  obtain ⟨b,made,begins⟩ := (cert.creation C step.known).creates step.lawful step.args
    (went.good.ticks C step.known) asks fun h => safe (wider (le_width step.known) h)
  refine Passed.next (l := [_]) ether ⟨.one ?_ (fun _ => Deed.noConfusion),?_⟩ rest
  · exact ⟨⟨b,made,begins,begins.decided⟩,trivial⟩
  rw [made]
  cases begins with
  | invalid | short | failed => exact went
  | done k r flow logs ready =>
    refine went.trans ?_
    have ⟨others,warm,spent,time,sized⟩ := birth_world (cert.alone C step.known) step.lawful step.args made
    have apart (a D) (h : (a,D) ∈ w.ours) : a ≠ o.me := by
      intro e
      subst e
      have fine := went.good.each _ D h id
      exact cert.code D fine.known (fine.code.symm.trans step.lawful.code)
    have rests : Rests K asked o.me C k :=
      ⟨_,by rw [time]; exact K.born step.known (birth_genuine step.lawful) step.args flow,ready⟩
    have ev : Evolves K asked Nobody w.ours o.world ((o.me,C) :: w.ours) k :=
      (Evolves.same (fun a D h _ => others a (apart a D h)) warm spent time).add id step.known step.lawful.native rests
    exact ⟨went.good.evolve ev (one_add good.one apart) (sized step.drift.sized),ev,
      fun ro => by rw [step.writes] at ro; contradiction⟩

theorem Passed.undone (lost : Passed K asked static w l u') (rest : Passed K asked static w l' v) :
    Passed K asked static w (l ++ l') v := fun good ether =>
  have ⟨met,went⟩ := rest good ether
  ⟨(lost good ether).1.append (.refl _ _) met fun _ m => m,went⟩

end

/-! #### Our own code -/

section
variable {f : Frame} {φ : Phase} {ws vs : List Talk} {p q : Process} {l l' : List Deed} {x : Bool} {a b : Outcome} {t : Call}

omit H in
theorem enter_stays [Hash] (h : step p = .enter t) : (resume t b).env.owner = p.env.owner ∧
    (resume t b).env.codeAt = p.env.codeAt := by
  have h := entered_step h
  unfold beginCall at h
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
theorem raised_empty (c : Creates p) (h : LocalCreate.step p = .next q) (made : raised p q ≠ .failed) :
    p.journal.ledger.code (Talk.mk p (.created q)).fresh = [] := by
  obtain ⟨value,off,size,rest,_,h⟩ := create_step c h
  have zero {j : State} {left : Nat} {d : Bytes} {p' : Process} (e : LocalCreate.pushResult p' j 0 left d = .next q) :
      False := by
    cases e; exact made rfl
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
  · cases m

theorem Stands.apart (h : Stands K asked C j f φ ws r p) {a : Address} (ne : ¬ a = f.owner) : p.env.owner ≠ a :=
  fun e => ne (e.symm.trans h.owner)

theorem Seen.halt {e : Exit} {left : Nat} (act : LocalCreate.step p = .halt e left) :
    Seen K asked j r p [] [] true (close j p e left) r := by
  intro C f φ ws _ _ _ here
  exact ⟨.nil,rfl,p,e,left,by rw [List.append_nil]; exact here,act,rfl,Nat.le_refl _,
    .refl _ _,fun _ _ _ _ => rfl⟩

theorem Seen.lost (cert : Certificate K.cs) (act : Lost r p) : Seen K asked j r p [] [] false a s := by
  intro C f φ ws known entry _ here
  have front := cert.runtime C known
  rcases act with bad | ⟨t,D,act,_,bad⟩
  · exact absurd bad (front.known entry here.path here.fair)
  · refine absurd ?_ bad
    rcases enter_code (top_enter act) with own | same
    · have own := own.trans here.owner
      exact ((front.calls entry here.path here.fair act).1 own).trans own.symm
    · exact same

/-- One instruction leaves the other contracts alone. -/
theorem Stands.step (cert : Certificate K.cs) (here : Stands K asked C j f φ ws r p) (act : LocalCreate.step p = .next q)
    (asks : ∀ b ∈ (moveCreate p).asked H, b ∈ asked) :
    Stands K asked C j f φ (ws ++ note p q) r q ∧ q.env.gas ≤ p.env.gas ∧
      Evolves K asked (· = f.owner) r p.journal r q.journal ∧ Quiet f.readOnly r p.journal q.journal := by
  have solid (a D) (h : (a,D) ∈ r) (ne : ¬ a = f.owner) : p.journal.ledger.code a ≠ [] := by
    have fine := here.good.each a D h ne
    rw [fine.code]; exact cert.code D fine.known
  have ev : Evolves K asked (· = f.owner) r p.journal r q.journal :=
    .same (fun a D h ne => same_alike (top_foreign (here.apart ne) (solid a D h ne) act).1)
      (top_warm act) (Nat.le_of_eq (top_supply act)) (top_time act)
  have stays := top_stays act
  have path : Path asked p (note p q) q := by
    have := Path.next act asks (.here q)
    rwa [List.append_nil] at this
  refine ⟨⟨here.path.trans path,fun v m t b e => ?_,top_fit here.fit act,stays.1.trans here.owner,
    stays.2.trans here.code,fun ro => (still_next (here.static ro) act).1,here.mem,(top_time act).trans here.time,
    here.good.evolve ev here.good.one (top_sized act here.good.sized)⟩,?_,ev,fun ro a D _ => ?_⟩
  · rcases List.mem_append.mp m with m | m
    · exact here.fair v m t b e
    · exact absurd e (note_plain m)
  · exact top_gas act
  · unfold account blockTime
    rw [(still_next (here.static ro) act).2]

theorem Seen.next (cert : Certificate K.cs) (act : LocalCreate.step p = .next q)
    (asks : ∀ b ∈ (moveCreate p).asked H, b ∈ asked) (rest : Seen K asked j r q l vs x a s) :
    Seen K asked j r p l (note p q ++ vs) x a s := by
  intro C f φ ws known entry past here
  obtain ⟨there,less,ev,quiet⟩ := here.step cert act asks
  obtain ⟨met,ok,z,e,left,fin,stop,result,cheap,ev',quiet'⟩ := rest known entry past there
  rw [List.append_assoc] at fin
  exact ⟨met.back ev fun _ => List.mem_append_right _,ok,z,e,left,fin,stop,result,Nat.le_trans cheap less,ev.trans ev',quiet.trans ev.kept quiet'⟩

/-- Our contract created one of ours. -/
theorem Seen.adopt (cert : Certificate K.cs) (safe : ¬ Collides H (width K.cs) asked) {D : Child} {args : List Nat} {value : Nat}
    (ours : Adopts K.cs p q D args value) (act : LocalCreate.step p = .next q)
    (asks : ∀ b ∈ (moveCreate p).asked H, b ∈ asked)
    (rest : Seen K asked j (if raised p q = .failed then r else ((Talk.mk p (.created q)).fresh,D) :: r) q l vs x a s) :
    Seen K asked j r p (.child D args value ⟨p,.created q⟩ :: l) (note p q ++ vs) x a s := by
  intro C f φ ws known entry past here
  obtain ⟨there,less,ev,quiet⟩ := here.step cert act asks
  obtain ⟨raises,apart⟩ := (cert.creation D ours.known).raises
    (fun h => safe (wider (le_width ours.known) h)) here.fit (here.code.trans here.owner.symm) rfl ours.clean ours.odd
    ours.creates act ours.makes ours.args (here.good.ticks D ours.known) asks (name := "")
  have met : (Deed.child D args value ⟨p,.created q⟩).Fits K asked := ⟨raises,trivial⟩
  have grown : Stands K asked C j f φ (ws ++ note p q)
        (if raised p q = .failed then r else ((Talk.mk p (.created q)).fresh,D) :: r) q ∧
      Evolves K asked (· = f.owner) r p.journal
        (if raised p q = .failed then r else ((Talk.mk p (.created q)).fresh,D) :: r) q.journal := by
    by_cases failed : raised p q = .failed
    · rw [ite_eq_left failed]; exact ⟨there,ev⟩
    rw [ite_eq_right failed]
    have empty := raised_empty ours.creates act failed
    have other : ¬ (Talk.mk p (.created q)).fresh = f.owner := fun e => apart failed (here.owner.trans e.symm)
    have fresh (a E) (h : (a,E) ∈ r) : a ≠ (Talk.mk p (.created q)).fresh := by
      intro e
      by_cases mine : a = f.owner
      · exact other (e.symm.trans mine)
      · have fine := here.good.each a E h mine
        exact cert.code E fine.known (fine.code.symm.trans (e ▸ empty))
    have native : precompile (Talk.mk p (.created q)).fresh = false :=
      Bool.eq_false_iff.mpr fun h => ours.odd (.inr h)
    have rests : Rests K asked (Talk.mk p (.created q)).fresh D q.journal := by
      have same : (Talk.mk p (.created q)).reply (.create "" D.package.spec.creation.inputs args value) = raised p q := rfl
      rw [same] at raises
      have made := failed
      revert raises failed
      generalize raised p q = answer
      intro raises failed
      cases raises with
      | barred | short | failed => exact absurd rfl failed
      | done r flow ready =>
        have real := child_genuine ours.creates act ours.makes made (apart made) here.fit.ether
        refine ⟨_,?_,ready⟩
        rw [top_time act]
        exact K.born ours.known real ours.args flow
    have grows := ev.add other ours.known native rests
    exact ⟨⟨there.path,there.fair,there.fit,there.owner,there.code,there.static,List.mem_cons_of_mem _ there.mem,there.time,
      here.good.evolve grows (one_add here.good.one fresh) there.good.sized⟩,grows⟩
  obtain ⟨met',ok,z,e,left,fin,stop,result,cheap,ev',quiet'⟩ := rest known entry past grown.1
  rw [List.append_assoc] at fin
  exact ⟨(Told.one (vs := []) met fun _ => Deed.noConfusion).append grown.2 (met'.back (.refl _ _) fun _ => List.mem_append_right _)
      fun _ m => (nomatch m),ok,z,e,left,fin,stop,result,Nat.le_trans cheap less,
    grown.2.trans ev',quiet.trans grown.2.kept quiet'⟩

/-- During a call our own contract is in a phase as well. -/
theorem Stands.inside (runtime : Frames C.package) (known : C ∈ K.cs)
    (entry : Entry C.package asked f.owner j f φ) (past : ∀ t, φ = .idle t → K.Holds C f.owner (blockTime j) t)
    (here : Stands K asked C j f φ ws r p) (act : LocalCreate.step p = .enter t) :
    Good K asked Nobody r t.entry ∧ ∀ a D, (a,D) ∈ r → ¬ a = f.owner →
      (D.package.rules asked a).Rel (account a p.journal) (account a t.entry) := by
  have go := top_enter act
  have time := (enter_time go).1
  have paid (a D) (_ : (a,D) ∈ r) (ne : ¬ a = f.owner) :
      (D.package.rules asked a).Rel (account a p.journal) (account a t.entry) := by
    obtain ⟨_,_,_,v,e⟩ := foreign_enter (here.apart ne) go
    have ⟨x,y,z⟩ := credit_alike e
    exact Package.like_rel x y z time
  refine ⟨⟨here.good.one,fun a D h _ => ?_,fun D h => by rw [time]; exact here.good.ticks D h,
    enter_sized go here.good.sized⟩,paid⟩
  by_cases mine : a = f.owner
  · subst mine
    cases here.good.one _ C D here.mem h
    obtain ⟨_,χ,at_,same⟩ := runtime.calls entry here.path here.fair act
    exact ⟨known,entry.native,χ,at_,fun u e => by rw [time,here.time]; exact past u (same u e)⟩
  · exact (here.good.each a D h mine).rel (paid a D h mine)

theorem Seen.call (runtime : ∀ C ∈ K.cs, Frames C.package) (act : LocalCreate.step p = .enter t)
    (child : Answered K asked r t.entry t.child l b r')
    (rest : Seen K asked j (settle ⟨t.entry,r⟩ r' b).ours (resume t b) l' vs x a s) :
    Seen K asked j r p (l ++ l') (⟨p,.called t b⟩ :: vs) x a s := by
  intro C f φ ws known entry past here
  have go := top_enter act
  obtain ⟨inside,paid⟩ := here.inside (runtime C known) known entry past act
  have sane := here.fit.enter go
  obtain ⟨met,gas,size,world,went⟩ := child inside sane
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
  have fair : Fair f.owner (C.package.rules asked f.owner) t b := by
    refine ⟨gas,size,ether,warm,sized,fun ⟨tick,_⟩ => ?_,fun ro => ?_⟩
    · have rel := went.moved.old _ C here.mem id
      have fine := (inside.each _ C here.mem id).rel rel
      rw [← world] at rel fine
      obtain ⟨φ,at_,_⟩ := fine.phase
      exact ⟨⟨by rw [show (account f.owner b.pending).time = _ from time]; exact tick,φ,at_⟩,rel⟩
    · rw [world]; exact went.quiet ro _ C here.mem
  have ev : Evolves K asked (· = f.owner) r p.journal (settle ⟨t.entry,r⟩ r' b).ours (resume t b).journal := by
    refine ⟨went.moved.kept,fun a D h ne => ?_,fun a D h => ?_,resume_warm go warm,?_,resume_time go time⟩
    · rw [ended]
      split
      · have := went.moved.old a D h id
        rw [← world] at this
        exact Package.rel_trans (paid a D h ne) this
      · rw [paused]; exact Package.like_rel rfl rfl rfl rfl
    · by_cases ok : b.exit.success = true
      · rcases went.moved.new a D h with old | ⟨_,k,native,rests⟩
        · exact .inl old
        by_cases mine : a = f.owner
        · subst mine
          cases went.good.one _ C D (went.moved.kept _ here.mem) h
          exact .inl here.mem
        · refine .inr ⟨mine,k,native,?_⟩
          unfold Rests at rests ⊢
          rw [ended,ite_eq_left ok,resume_time go time,← before,← time]
          rwa [← world] at rests
      · unfold settle at h
        rw [ite_eq_right ok] at h
        exact .inl h
    · change supply (if b.exit.success then b.pending else t.suspended.journal).ledger.balance ≤ _
      split
      · exact Nat.le_trans ether (Nat.le_of_eq supplies.1)
      · exact Nat.le_of_eq supplies.2
  have there : Stands K asked C j f φ (ws ++ [⟨p,.called t b⟩]) (settle ⟨t.entry,r⟩ r' b).ours (resume t b) := by
    have ⟨own,code⟩ := enter_stays (b := b) go
    refine ⟨here.path.trans (.call act (.here _)),fun v m t' b' e => ?_,here.fit.answer go gas ether,own.trans here.owner,
      code.trans here.code,fun ro => (still_enter (here.static ro) go).2.2.1,went.moved.kept _ here.mem,
      (resume_time go time).trans here.time,here.good.evolve ev went.good.one (resume_sized go here.good.sized sized)⟩
    rcases List.mem_append.mp m with m | m
    · exact here.fair v m t' b' e
    · rw [List.mem_singleton.mp m] at e
      cases e; exact fair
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
  have told : Told K asked (· = f.owner) r p.journal (⟨p,.called t b⟩ :: vs) l := by
    refine ⟨met.fits,fun u m => ?_⟩
    cases met.links u m with
    | known h => exact .known h
    | running own => exact own.elim
    | here _ mem rel =>
      by_cases mine : u.frame.owner = f.owner
      · exact .running mine (fun D h => here.good.one _ _ _ h mem) p t b List.mem_cons_self rel
      · exact .here mine mem (Package.rel_trans (paid _ _ mem mine) rel)
  obtain ⟨met',ok,z,e,left,fin,stop,result,cheap,ev',quiet'⟩ := rest known entry past there
  rw [List.append_assoc] at fin
  have less := (enter_gas go gas).2
  exact ⟨told.append ev (met'.back (.refl _ _) fun _ => List.mem_cons_of_mem _) (fun _ m => m),ok,z,e,left,fin,stop,result,by omega,
    ev.trans ev',quiet.trans ev.kept quiet'⟩

/-- A frame of ours is finished, and its certificate says what it did. -/
theorem Answered.ours (cert : Certificate K.cs) (safe : ¬ Collides H (width K.cs) asked) (mem : (f.owner,C) ∈ r)
    (code : f.codeAt = f.owner) (run : Seen K asked j r (start j f) l vs x a s) :
    Answered K asked r j f (l ++ [.visit ⟨C,j,f,vs,x,a⟩]) a s := by
  intro good sane
  have fine := good.each _ C mem id
  obtain ⟨φ,at_,past⟩ := fine.phase
  have entry (φ) (at_ : C.package.At asked (account f.owner j) φ) : Entry C.package asked f.owner j f φ :=
    ⟨⟨rfl,code⟩,fine.native,sane,good.sized,good.ticks C fine.known,at_,fun h => safe (wider (le_width fine.known) h)⟩
  obtain ⟨met,rfl,q,e,left,fin,stop,rfl,cheap,ev,quiet⟩ := run fine.known (entry φ at_) past
    ⟨.here _,fun _ m => absurd m List.not_mem_nil,sane.start,rfl,code,id,mem,rfl,
      ⟨good.one,fun a D h _ => good.each a D h id,good.ticks,good.sized⟩⟩
  rw [List.nil_append] at fin
  have acts (φ) (at_ : C.package.At asked (account f.owner j) φ) :=
    (cert.runtime C fine.known).acts (entry φ at_) fin.path fin.fair stop
  have visit : (Deed.visit ⟨C,j,f,vs,true,close j q e left⟩).Fits K asked :=
    ⟨⟨rfl,⟨φ,at_,fun s e => K.reached (past s e)⟩,acts⟩,⟨φ,at_,past⟩⟩
  have told : Told K asked Nobody r j [] (l ++ [.visit ⟨C,j,f,vs,true,close j q e left⟩]) := by
    refine ⟨fun d m => (List.mem_append.mp m).elim (met.fits d) fun m => List.mem_singleton.mp m ▸ visit,fun u m => ?_⟩
    rcases List.mem_append.mp m with m | m
    · cases met.links u m with
      | known h => exact .known (h.more fun _ => List.mem_append_left _)
      | here _ mem rel => exact .here id mem rel
      | running own one p t b made inside =>
        exact .known (.within _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (one C (own ▸ mem)) own.symm
          p t b made inside)
    · cases List.mem_singleton.mp m
      exact .here id mem (Package.like_rel rfl rfl rfl rfl)
  have ⟨spare,short⟩ := top_ends fin.fit stop
  have rel : (C.package.rules asked f.owner).Rel (account f.owner j) (account f.owner (close j q e left).pending) := by
    obtain ⟨_,first,_⟩ := acts φ at_
    refine ⟨(first.later rfl sane).2.2,?_,fun φ at_ => ?_⟩
    · change blockTime (if e.success then q.journal else j) = blockTime j
      split
      · exact ev.time
      · rfl
    · obtain ⟨ψ,act,after⟩ := acts φ at_
      have ⟨later,same,_⟩ := act.later rfl sane
      exact ⟨ψ,after,later,fun e => by rw [same e]⟩
  refine ⟨told,
    Nat.le_trans spare cheap,short,?_,?_⟩
  · unfold settle close
    dsimp only
    split <;> rfl
  by_cases ok : e.success = true
  · have world : (close j q e left).pending = q.journal := ite_eq_left ok
    rw [world] at rel
    have : settle ⟨j,r⟩ s (close j q e left) = ⟨q.journal,s⟩ := by
      unfold settle; rw [ite_eq_left (show (close j q e left).exit.success = true from ok),world]
    rw [this]
    have ev' : Evolves K asked Nobody r j s q.journal := by
      refine ⟨ev.kept,fun a D h _ => ?_,fun a D h => ?_,ev.warm,ev.ether,ev.time⟩
      · by_cases mine : a = f.owner
        · subst mine
          cases good.one _ C D mem h
          exact rel
        · exact ev.old a D h mine
      · rcases ev.new a D h with h | ⟨_,h⟩
        · exact .inl h
        · exact .inr ⟨id,h⟩
    exact ⟨good.evolve ev' fin.good.one fin.good.sized,ev',quiet⟩
  · have : settle ⟨j,r⟩ s (close j q e left) = ⟨j,r⟩ := by
      unfold settle; rw [ite_eq_right (show ¬ (close j q e left).exit.success = true from ok)]
    rw [this]
    exact ⟨good,.refl _ _,fun _ _ _ _ => rfl⟩

theorem Answered.others {w : Chain} (steps : Passed K asked f.readOnly ⟨j,r⟩ l w)
    (post : a.pending = if a.exit.success = true then w.state else j) (gas : a.gasLeft ≤ f.gas)
    (size : (data a.exit).length < modulus) : Answered K asked r j f l a w.ours := by
  intro good sane
  obtain ⟨met,went⟩ := steps good sane.ether
  refine ⟨met,gas,size,?_,?_⟩ <;> unfold settle <;> split
  next ok => rfl
  next ok => rw [post,ite_eq_right ok]
  next ok => rw [post,ite_eq_left ok]; exact went
  next ok => exact ⟨good,.refl _ _,fun _ _ _ _ => rfl⟩

end

/-! #### Together -/

variable {static : Bool} {l : List Deed} {w v : Chain}

theorem Steps.passed (cert : Certificate K.cs) (safe : ¬ Collides H (width K.cs) asked)
    (steps : Steps K.cs asked static w l v) : Passed K asked static w l v := by
  refine Steps.rec (motive_1 := fun j r p l vs x a s _ => Seen K asked j r p l vs x a s)
    (motive_2 := fun r j f l a s _ => Answered K asked r j f l a s)
    (motive_3 := fun static w l v _ => Passed K asked static w l v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ steps
  · exact fun act => Seen.halt act
  · exact fun act _ => Seen.lost cert act
  · exact fun act asks _ ih => Seen.next cert act asks ih
  · exact fun ours act asks _ ih => Seen.adopt cert safe ours act asks ih
  · exact fun act _ _ child rest => Seen.call cert.runtime act child rest
  · exact fun mem code _ ih => Answered.ours cert safe mem code ih
  · exact fun _ _ post gas size ih => Answered.others ih post gas size
  · exact fun _ => Passed.done
  · exact fun step _ ih good ether => Passed.next (l := []) ether
      ⟨.nil,step.went good⟩ ih
  · exact fun step _ _ call rest => Passed.enter step call rest
  · exact fun step asks _ ih => Passed.create cert safe step asks ih
  · exact fun _ _ lost rest => Passed.undone lost rest

/-- Between two transactions every contract rests. -/
structure Rested (K : Lore) (asked : List Bytes) (w : Chain) : Prop where
  one : ∀ a C D, (a,C) ∈ w.ours → (a,D) ∈ w.ours → C = D
  each : ∀ a C, (a,C) ∈ w.ours → C ∈ K.cs ∧ precompile a = false ∧ Rests K asked a C w.state

theorem Opens.rests (opens : Opens K.cs w k) (h : (a,C) ∈ w.ours) (rests : Rests K asked a C w.state)
    (ages : K.Ages (blockTime w.state) (blockTime k)) : Rests K asked a C k := by
  obtain ⟨s,past,at_⟩ := rests
  obtain ⟨code,words,brief,lock,stands,valid⟩ := at_
  refine ⟨s,K.ages past ages,(opens.code a C h).trans code,?_,?_,?_,?_,valid⟩
  · change ∀ x, _ → k.ledger.state.current a x < _
    rw [opens.storage a C h]; exact words
  · change ∀ x, _ → k.ledger.state.transient a x < _
    rcases opens.transient a C h with e | e <;> rw [e]
    · exact brief
    · exact fun _ _ => Nat.two_pow_pos 256
  · unfold Package.lock at lock ⊢
    split
    · rfl
    next g eq =>
      rw [eq] at lock
      change k.ledger.state.transient a g = 0
      rcases opens.transient a C h with e | e <;> rw [e]
      exact lock
  · change Represents _ _ (k.ledger.state.current a) _
    rw [opens.storage a C h]; exact stands

/-- A history whose block times follow each other as this lore needs. -/
inductive Chronicle (K : Lore) (asked : List Bytes) : Chain → List Deed → Chain → Prop
  | done (w : Chain) : Chronicle K asked w [] w
  | next {w v u : Chain} {k : State} {l l' : List Deed} (opens : Opens K.cs w k)
      (ages : K.Ages (blockTime w.state) (blockTime k)) (steps : Steps K.cs asked false ⟨k,w.ours⟩ l v)
      (rest : Chronicle K asked v l' u) : Chronicle K asked w (l ++ l') u

theorem Chronicle.explained (cert : Certificate K.cs)
    (safe : ¬ Collides H (width K.cs) asked) (past : Chronicle K asked w l v) (rested : Rested K asked w) :
    (∀ d ∈ l, d.Fits K asked) ∧ (∀ u, .visit u ∈ l → u.Comes asked l) ∧ Rested K asked v := by
  induction past with
  | done w => exact ⟨fun _ m => absurd m List.not_mem_nil,fun _ m => absurd m List.not_mem_nil,rested⟩
  | @next w v u k l l' opens ages steps _ ih =>
    have now (a C) (h : (a,C) ∈ w.ours) := opens.rests h (rested.each a C h).2.2 ages
    have good : Good K asked Nobody w.ours k := ⟨rested.one,fun a C h _ =>
      (now a C h).fine (rested.each a C h).1 (rested.each a C h).2.1,opens.ticks,opens.sized⟩
    obtain ⟨met,went⟩ := steps.passed cert safe good opens.ether
    have ⟨rest,links,final⟩ := ih ⟨went.good.one,fun a C h => by
      rcases went.moved.new a C h with h | ⟨_,h⟩
      · have ⟨known,native,_⟩ := rested.each a C h
        exact ⟨known,native,(now a C h).rel known (went.moved.old a C h id)⟩
      · exact h⟩
    refine ⟨fun d m => (List.mem_append.mp m).elim (met.fits d) (rest d),fun u m => ?_,final⟩
    rcases List.mem_append.mp m with m | m
    · cases met.links u m with
      | known h => exact h.more fun _ => List.mem_append_left _
      | running own => exact own.elim
      | here _ mem rel =>
        obtain ⟨s,_,at_⟩ := (now _ _ mem).rel (rested.each _ _ mem).1 rel
        exact .rests s at_
    · exact (links u m).more fun _ => List.mem_append_right _

/-- At the beginning there is no contract of ours. -/
theorem Rested.none (j : State) : Rested K asked ⟨j,[]⟩ :=
  ⟨fun _ _ _ m => absurd m List.not_mem_nil,fun _ _ m => absurd m List.not_mem_nil⟩

theorem History.plain (past : History cs asked w l v) : Chronicle (.plain cs) asked w l v := by
  induction past with
  | done w => exact .done w
  | next opens steps _ ih => exact .next opens trivial steps ih

/-- Every history is explained, if no two of the hashed inputs collide. -/
theorem Certificate.exact (cert : Certificate cs) {j : State}
    (past : History cs asked ⟨j,[]⟩ l w) (safe : ¬ Collides H (width cs) asked) : Explained asked l w :=
  have ⟨met,_,rested⟩ := past.plain.explained cert safe (.none j)
  ⟨fun d m => (met d m).meets,fun a C m => (rested.each a C m).2.2⟩

/-- Every visit finds its contract at rest or in a call that is in the log. In
    the second case the state now follows from the state in the call by the
    methods that were open. `Visit.Meets` of the calling visit says which. -/
theorem Certificate.nested (cert : Certificate cs) {j : State}
    (past : History cs asked ⟨j,[]⟩ l w) (safe : ¬ Collides H (width cs) asked) {u : Visit} (mem : .visit u ∈ l) :
    (∃ s, u.contract.package.At asked (account u.frame.owner u.world) (.idle s)) ∨
    ∃ v p t b, .visit v ∈ l ∧ v.contract = u.contract ∧ v.frame.owner = u.frame.owner ∧
      ⟨p,.called t b⟩ ∈ v.talks ∧ ∀ φ, u.contract.package.At asked (account u.frame.owner t.entry) φ →
        ∃ ψ, u.contract.package.At asked (account u.frame.owner u.world) ψ ∧
          u.contract.package.Later u.frame.owner (blockTime t.entry) φ ψ := by
  have ⟨_,links,_⟩ := past.plain.explained cert safe (.none j)
  cases links u mem with
  | rests s at_ => exact .inl ⟨s,at_⟩
  | within v there contract owner p t b made inside =>
    refine .inr ⟨v,p,t,b,there,contract,owner,made,fun φ at_ => ?_⟩
    have ⟨ψ,after,later,_⟩ := inside.2.2 φ at_
    exact ⟨ψ,after,later⟩

end
end Open
end Hence.Core
