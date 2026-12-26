import Hence.Core.Sound.History

/-! The exact machine is one of the possible histories.

Other code is abstract in `Open`. Here it is the modelled machine. A
transaction calls any contract or creates one of ours, with pauses between the
transactions. The called contracts can create others, but a constructor inside
a call runs only if it calls and creates nothing itself. `Certificate.mined`
says that a certificate covers all of this, and that every contract that any
code created from the initcode of a package is one of ours. So the hypotheses
of `Drift`, `Enters`, `Starts` and `Opens` can be met.

Outside of this machine are foreign constructors that make calls or create
contracts, transactions that create a contract of somebody else, CREATE2,
SELFDESTRUCT and precompiles. `Steps` allows for them, but nothing here shows
it. -/
namespace Hence.Core.Open
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

section
variable [H : Hash] {cs : List Child} {asked : List Bytes} {r : Ours} {static : Bool} {w v u : Chain}
  {l l' : List Deed} {j k entry : State} {p q : Process} {t : Call} {a b : Outcome} {f : Frame}

/-! ### Sequences of steps -/

/-- Induction over the steps of one part of other code. -/
theorem Steps.along {motive : Bool → Chain → List Deed → Chain → Prop}
    (done : ∀ static w, motive static w [] w)
    (drift : ∀ {static w v k l}, Drift static w k → motive static ⟨k,w.ours⟩ l v → motive static w l v)
    (enter : ∀ {static w v k C f l l' a s}, Enters static w C f k → Called cs asked w.ours k f l a s →
      motive static (settle w s a) l' v → motive static w (l ++ l') v)
    (create : ∀ {static w v C o l}, Starts cs static w C o →
      (∀ b ∈ (birthGame o (C.package.initcode C.init o)).asked H, b ∈ asked) →
      motive static (founded o C w.ours (birth o (C.package.initcode C.init o))) l v →
      motive static w (.birth C o (birth o (C.package.initcode C.init o)) :: l) v)
    (undone : ∀ {static w v u l l'}, Steps cs asked static w l u → motive static w l u → motive static w l' v → motive static w (l ++ l') v)
    (x : Steps cs asked static w l v) : motive static w l v := by
  refine Steps.rec (motive_1 := fun _ _ _ _ _ _ _ _ _ => True) (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun static w l v _ => motive static w l v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x
  all_goals try (intros; trivial)
  · exact fun w => done _ w
  · exact fun step _ ih => drift step ih
  · exact fun step call _ _ ih => enter step call ih
  · exact fun step asks _ ih => create step asks ih
  · exact fun lost _ one two => undone lost one two

theorem Steps.trans (x : Steps cs asked static w l v) : Steps cs asked static v l' u → Steps cs asked static w (l ++ l') u := by
  refine Steps.along (motive := fun static w l v => Steps cs asked static v l' u → Steps cs asked static w (l ++ l') u)
    (fun _ _ y => y) (fun step ih y => .drift step (ih y)) (fun step call ih y => ?_)
    (fun step asks ih y => .create step asks (ih y)) (fun lost _ ih y => ?_) x
  · rw [List.append_assoc]; exact .enter step call (ih y)
  · rw [List.append_assoc]; exact .undone lost (ih y)

/-- What is possible in a static call is possible in any other. -/
theorem Steps.freely (x : Steps cs asked static w l v) : Steps cs asked false w l v := by
  have loose {static w k} (d : Drift static w k) : Drift false w k :=
    ⟨fun a C h => have ⟨v,e,_⟩ := d.kept a C h; ⟨v,e,nofun⟩,d.time,d.ether,d.warm,d.codes,d.sized⟩
  exact Steps.along (motive := fun _ w l v => Steps cs asked false w l v) (fun _ w => .done w)
    (fun step ih => .drift (loose step) ih)
    (fun step call ih => .enter ⟨step.ours,step.code,nofun,step.paid,step.time,step.ether,step.warm,step.codes,step.sized,step.sane⟩
      call ih)
    (fun step asks ih => .create ⟨step.known,rfl,loose step.drift,step.lawful⟩ asks ih)
    (fun _ lost ih => .undone lost ih) x

theorem Steps.lower {ro : Bool} (x : Steps cs asked static w l v) (h : ro = true → static = true) :
    Steps cs asked ro w l v := by
  cases ro with
  | false => exact x.freely
  | true => rw [h rfl] at x; exact x

omit H in
/-- A drift that leaves our accounts exactly as they are. -/
theorem Drift.same (alike : ∀ a C, (a,C) ∈ r → account a k = account a j) (time : blockTime k = blockTime j)
    (ether : supply k.ledger.balance ≤ supply j.ledger.balance) (warm : Warmer j k) (codes : CodeStays j k) (sized : Sized k) :
    Drift static ⟨j,r⟩ k :=
  ⟨fun a C h => ⟨0,alike a C h,fun _ => rfl⟩,time,ether,warm,codes,sized⟩

/-! ### Frames of the machine -/

omit H in
/-- The value that a call of the machine carries is what the account receives. -/
theorem enter_paid [Hash] {me : Address} (foreign : p.env.owner ≠ me) (h : step p = .enter t) :
    account me t.entry = (account me p.journal).credit (if me = t.child.owner then t.child.value else 0) := by
  have e := entered (entered_step h)
  have base : account me t.suspended.journal = account me p.journal := by rw [e.touch]; rfl
  have src : t.suspended.env.owner ≠ me := e.owner ▸ foreign
  have route := e.dispatch
  have paid : (if me = t.child.owner then t.child.value else 0) = if me = t.msg.target then t.msg.transfer else 0 := by
    unfold Frame.child at route
    unfold Message.transfer
    split at route
    next kind =>
      split at route <;> try contradiction
      rw [← Option.some.inj route,kind]
    next kind => rw [← Option.some.inj route,kind]
    next kind => rw [← Option.some.inj route,kind]; dsimp only; rw [ite_eq_right (Ne.symm foreign),ite_self]
  rw [paid,← base]
  by_cases pays : t.msg.transfer = 0 ∨ t.suspended.env.owner = t.msg.target
  · have none_ : (if me = t.msg.target then t.msg.transfer else 0) = 0 := by
      split
      next to => exact pays.resolve_right fun e => src (e.trans to.symm)
      · rfl
    rw [none_]
    simp only [account,blockTime,Ticket.entry,Ledger.transfer,ite_eq_left pays]; rfl
  · by_cases to : me = t.msg.target
    · rw [ite_eq_left to]
      simp only [account,blockTime,Ticket.entry,Ledger.transfer,ite_eq_right pays,Account.credit,
        ite_eq_right (Ne.symm src),ite_eq_left to]
      rw [← to]
    · rw [ite_eq_right to]
      simp only [account,blockTime,Ticket.entry,Ledger.transfer,ite_eq_right pays,Account.credit,
        ite_eq_right (Ne.symm src),ite_eq_right to]
      rfl

/-! ### Worlds along a run -/

/-- What every instruction and every call respects, whoever executes it. -/
structure Later (j k : State) : Prop where
  time : blockTime k = blockTime j
  ether : supply k.ledger.balance ≤ supply j.ledger.balance
  warm : Warmer j k
  codes : ∀ c, j.ledger.code c ≠ [] → k.ledger.code c = j.ledger.code c

omit H in
theorem Later.stays (x : Later j k) : CodeStays j k := fun c h => by rw [x.codes c h]; exact h

omit H in
theorem Later.refl (j : State) : Later j j := ⟨rfl,Nat.le_refl _,.refl j,fun _ _ => rfl⟩

omit H in
theorem Later.trans (x : Later j k) (y : Later k entry) : Later j entry :=
  ⟨y.time.trans x.time,Nat.le_trans y.ether x.ether,x.warm.trans y.warm,fun c h =>
    (y.codes c (x.codes c h ▸ h)).trans (x.codes c h)⟩

theorem Later.next (h : LocalCreate.step p = .next q) : Later p.journal q.journal := by
  refine ⟨top_time h,Nat.le_of_eq (top_supply h),top_warm h,fun c solid => ?_⟩
  by_cases made : Creates p
  · obtain ⟨_,_,_,_,_,h⟩ := create_step made h; exact create_codes h solid
  · rw [step_plain made] at h; rw [next_code h]

theorem Later.enter (h : step p = .enter t) : Later p.journal t.entry ∧ Later p.journal t.suspended.journal := by
  have e := entered (entered_step h)
  have ⟨inside,paused⟩ := supply_enter h
  exact ⟨⟨(enter_time h).1,Nat.le_of_eq inside,(enter_warm h).1,fun c _ => by rw [child_code h]⟩,
    (enter_time h).2,Nat.le_of_eq paused,(enter_warm h).2,fun c _ => by rw [e.touch]; rfl⟩

omit H in
theorem Later.depth (n : Nat) : Later j {j with depth := n} := ⟨rfl,Nat.le_refl _,⟨fun _ h => h,fun _ _ h => h⟩,fun _ _ => rfl⟩

/-- The machine with CREATE in calls at any depth, if the constructor calls and creates nothing itself.
    All that it hashes is in `asked`. The list has every creation by any code, except in calls that
    failed. -/
inductive Runs (asked : List Bytes) : State → Process → Outcome → List Talk → Prop
  | halt {entry : State} {p : Process} {e : Exit} {left : Nat} (act : LocalCreate.step p = .halt e left) :
      Runs asked entry p (close entry p e left) []
  | next {entry : State} {p q : Process} {a : Outcome} {ms : List Talk} (act : LocalCreate.step p = .next q)
      (asks : ∀ b ∈ (moveCreate p).asked H, b ∈ asked) (rest : Runs asked entry q a ms) :
      Runs asked entry p a (note p q ++ ms)
  | enter {entry : State} {p : Process} {t : Call} {a b : Outcome} {ms ms' : List Talk} (act : LocalCreate.step p = .enter t)
      (child : Runs asked t.entry (start t.entry t.child) b ms) (rest : Runs asked entry (resume t b) a ms') :
      Runs asked entry p a ((if b.exit.success = true then ms else []) ++ ms')

/-- The end of a run. -/
structure Ending (entry : State) (p : Process) (a : Outcome) : Prop where
  good : a.exit.success = true → Later p.journal a.pending ∧ Sized a.pending
  bad : a.exit.success = false → a.pending = entry
  gas : a.gasLeft ≤ p.env.gas
  size : (data a.exit).length < 2^64

theorem Ending.answer (x : Ending t.entry (start t.entry t.child) b) (act : step p = .enter t) (fit : Fit p)
    (sized : Sized p.journal) : Fit (resume t b) ∧ Sized (resume t b).journal ∧ Later p.journal (resume t b).journal ∧
      (b.exit.success = true → Later b.pending (resume t b).journal) := by
  have ⟨inside,paused⟩ := Later.enter act
  have shape : (resume t b).journal = {(if b.exit.success then b.pending else t.suspended.journal) with
    depth := t.suspended.journal.depth} := rfl
  cases ok : b.exit.success with
  | true =>
    have ⟨later,small⟩ := x.good ok
    rw [ok] at shape
    exact ⟨fit.answer act x.gas later.ether,resume_sized act sized small,
      shape ▸ (inside.trans later).trans (.depth _),fun _ => shape ▸ .depth _⟩
  | false =>
    have same := x.bad ok
    rw [ok] at shape
    refine ⟨fit.answer act x.gas (by rw [same]; exact Nat.le_refl _),resume_sized act sized ?_,
      shape ▸ paused.trans (.depth _),nofun⟩
    rw [same]; exact enter_sized act sized

theorem Runs.ending {ms : List Talk} (run : Runs asked entry p a ms) (fit : Fit p) (sized : Sized p.journal) : Ending entry p a := by
  induction run with
  | @halt entry p e left act =>
    have ⟨gas,size⟩ := top_ends fit act
    refine ⟨fun ok => ?_,fun ok => ?_,gas,size⟩
    · have ok : e.success = true := ok
      rw [close,ite_eq_left ok]; exact ⟨.refl _,sized⟩
    · have ok : e.success = false := ok
      rw [close,ok]; rfl
  | next act _ _ ih =>
    have x := ih (top_fit fit act) (top_sized act sized)
    exact ⟨fun ok => ⟨(Later.next act).trans (x.good ok).1,(x.good ok).2⟩,x.bad,Nat.le_trans x.gas (top_gas act),x.size⟩
  | enter act _ _ inner outer =>
    have act := top_enter act
    have child := inner (fit.enter act).start (enter_sized act sized)
    have ⟨fit',sized',later,_⟩ := child.answer act fit sized
    have x := outer fit' sized'
    have paid := (enter_gas act child.gas).2
    exact ⟨fun ok => ⟨later.trans (x.good ok).1,(x.good ok).2⟩,x.bad,by have := x.gas; omega,x.size⟩

/-! ### A run is a history

`r` are our contracts in the world of `p`. The history follows every creation
of one of our contracts by our own code. -/

/-- Our contracts have code. -/
def Solid (r : Ours) (j : State) : Prop := ∀ c C, (c,C) ∈ r → j.ledger.code c ≠ []

omit H in
theorem Solid.later (h : Solid r j) (x : Later j k) : Solid r k := fun c C m => by rw [x.codes c (h c C m)]; exact h c C m

/-- The frame runs the code of its account, if that is ours, and there is
    something to run. -/
structure Proper (r : Ours) (p : Process) : Prop where
  routed : ∀ C, (p.env.owner,C) ∈ r → p.env.codeAt = p.env.owner
  alive : p.journal.ledger.code p.env.owner ≠ [] ∨ image p = []

/-- The log names every contract that our code created from the initcode of a
    package. `vs` are the calls and creations of the frame. -/
def Names (cs : List Child) (l : List Deed) (vs : List Talk) : Prop :=
  ∀ p q, ⟨p,.created q⟩ ∈ vs → (∃ C data value, Adopts cs p q C data value) →
    ∃ C data value, .child C data value ⟨p,.created q⟩ ∈ l

/-- The same for all frames of our code in a log. -/
def Complete (cs : List Child) (l : List Deed) : Prop := ∀ v, .visit v ∈ l → Names cs l v.talks

/-- Every contract that one of these creations made from the initcode of a package is one of ours. -/
def Born (cs : List Child) (ms : List Talk) (s : Ours) : Prop :=
  ∀ p q, ⟨p,.created q⟩ ∈ ms → (∃ C data value, Adopts cs p q C data value) → ¬ (raised p q).Fails →
    ∃ C data value, Adopts cs p q C data value ∧ ((Talk.mk p (.created q)).fresh,C) ∈ s

omit H in
theorem Born.more {ms : List Talk} {s u : Ours} (h : Born cs ms s) (sub : ∀ x ∈ s, x ∈ u) : Born cs ms u :=
  fun p q m x made => have ⟨C,args,value,adopts,m⟩ := h p q m x made; ⟨C,args,value,adopts,sub _ m⟩

omit H in
theorem Born.append {ms ms' : List Talk} {s : Ours} (x : Born cs ms s) (y : Born cs ms' s) : Born cs (ms ++ ms') s :=
  fun p q m => (List.mem_append.mp m).elim (x p q) (y p q)

omit H in
theorem Born.nil {s : Ours} : Born cs [] s := fun _ _ m => absurd m List.not_mem_nil

/-- New contracts of ours stand where there was no code. -/
structure Grown (cs : List Child) (r : Ours) (j : State) (ms : List Talk) (s : Ours) (a : Outcome) : Prop where
  fresh : ∀ c C, (c,C) ∈ s → (c,C) ∈ r ∨ j.ledger.code c = []
  solid : a.exit.success = true → Solid s a.pending
  kept : ∀ c C, (c,C) ∈ r → (c,C) ∈ s
  born : a.exit.success = true → Born cs ms s

omit H in
theorem Names.more {vs : List Talk} (h : Names cs l vs) (sub : ∀ d ∈ l, d ∈ l') : Names cs l' vs := fun p q m x =>
  have ⟨C,args,value,m⟩ := h p q m x
  ⟨C,args,value,sub _ m⟩

omit H in
theorem Complete.append (x : Complete cs l) (y : Complete cs l') : Complete cs (l ++ l') := fun v m =>
  (List.mem_append.mp m).elim (fun m => (x v m).more fun _ => List.mem_append_left _)
    (fun m => (y v m).more fun _ => List.mem_append_right _)

omit H in
theorem Complete.nil : Complete cs [] := fun _ m => absurd m List.not_mem_nil

/-- A frame without code stops at once. -/
theorem empty_halts (h : image p = []) : ∃ e left, LocalCreate.step p = .halt e left := by
  have plain : ¬ Creates p := by unfold Creates; rw [h]; simp
  rw [step_plain plain,step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [h]
  exact ⟨_,_,rfl⟩

theorem Proper.next (h : Proper r p) (act : LocalCreate.step p = .next q) : Proper r q := by
  have ⟨owner,code⟩ := top_stays act
  refine ⟨fun C m => ?_,.inl ?_⟩
  · rw [owner] at m ⊢; rw [code]; exact h.routed C m
  · rcases h.alive with solid | none_
    · rw [owner,(Later.next act).codes _ solid]; exact solid
    · obtain ⟨e,left,stop⟩ := empty_halts none_
      rw [stop] at act; contradiction

theorem Proper.solid (h : Proper r p) (act : LocalCreate.step p = .enter t) :
    p.journal.ledger.code p.env.owner ≠ [] := h.alive.resolve_right fun none_ => by
  obtain ⟨e,left,stop⟩ := empty_halts none_
  rw [stop] at act; contradiction

theorem Proper.resume (h : Proper r p) (act : LocalCreate.step p = .enter t)
    (later : Later p.journal (resume t b).journal) : Proper r (resume t b) := by
  have ⟨owner,code⟩ := enter_stays (b := b) (top_enter act)
  have solid := h.solid act
  refine ⟨fun C m => ?_,.inl ?_⟩
  · rw [owner] at m ⊢; rw [code]; exact h.routed C m
  · rw [owner,later.codes _ solid]; exact solid

omit H in
/-- More contracts of ours do not change this, if they stand where there was no code. -/
theorem Proper.grow (h : Proper r p) (solid : k.ledger.code p.env.owner ≠ []) {s : Ours}
    (fresh : ∀ c C, (c,C) ∈ s → (c,C) ∈ r ∨ k.ledger.code c = []) : Proper s p :=
  ⟨fun C m => (fresh _ C m).elim (h.routed C) fun e => absurd e solid,h.alive⟩

theorem Proper.start (h : Proper r p) (act : LocalCreate.step p = .enter t)
    (routed : ∀ C, (t.child.owner,C) ∈ r → t.child.codeAt = t.child.owner) : Proper r (start t.entry t.child) := by
  refine ⟨routed,?_⟩
  have solid := h.solid act
  have act := top_enter act
  rcases enter_code act with own | same
  · refine .inl ?_
    change t.entry.ledger.code t.child.owner ≠ []
    rw [child_code act,own]; exact solid
  · by_cases none_ : t.entry.ledger.code t.child.owner = []
    · refine .inr ?_
      change t.entry.ledger.code t.child.codeAt = []
      rw [same]; exact none_
    · exact .inl none_

omit H in
theorem Later.drift (x : Later p.journal k) (sized : Sized k)
    (alike : ∀ c C, (c,C) ∈ r → account c k = account c p.journal) : Drift static ⟨p.journal,r⟩ k :=
  .same alike x.time x.ether x.warm x.stays sized

/-- What is claimed about the rest of a frame. -/
structure Explains (cs : List Child) (asked : List Bytes) (entry : State) (p : Process) (a : Outcome) (ms : List Talk)
    (r : Ours) : Prop where
  own : ∀ C, (p.env.owner,C) ∈ r → ∃ l vs x s, Own cs asked entry r p l vs x a s ∧ Grown cs r p.journal ms s a ∧
    Complete cs l ∧ Names cs l vs
  other : (∀ C, (p.env.owner,C) ∉ r) → ∃ l w, Steps cs asked p.env.readOnly ⟨p.journal,r⟩ l w ∧
    (a.exit.success = true → a.pending = w.state) ∧ Grown cs r p.journal ms w.ours a ∧ Complete cs l

theorem Explains.halt {e : Exit} {left : Nat} (solid : Solid r p.journal) (act : LocalCreate.step p = .halt e left) :
    Explains cs asked entry p (close entry p e left) [] r := by
  have grown : Grown cs r p.journal [] r (close entry p e left) := ⟨fun _ _ m => .inl m,fun ok => by
    have ok : e.success = true := ok
    rw [close,ite_eq_left ok]; exact solid,fun _ _ m => m,fun _ => .nil⟩
  exact ⟨fun C _ => ⟨[],[],true,r,.halt act,grown,.nil,fun _ _ m => absurd m List.not_mem_nil⟩,fun _ =>
    ⟨[],⟨p.journal,r⟩,.done _,fun ok => by
      have ok : e.success = true := ok
      rw [close,ite_eq_left ok],grown,.nil⟩⟩

omit H in
theorem note_created {p' q' : Process} (m : ⟨p',.created q'⟩ ∈ note p q) : p' = p ∧ q' = q := by
  unfold note at m
  split at m
  · cases List.mem_singleton.mp m; exact ⟨rfl,rfl⟩
  split at m
  · cases List.mem_singleton.mp m
  · cases List.mem_singleton.mp m
  · cases m

omit H in
theorem Later.empty (x : Later j k) {c : Address} (h : k.ledger.code c = []) : j.ledger.code c = [] :=
  Decidable.not_not.mp fun ne => ne (by rw [← x.codes c ne]; exact h)

/- The address is a concrete Keccak hash. Nothing here depends on its value. -/
attribute [local irreducible] EVM.Create.address

omit H in
/-- The world of an order that does the same as a CREATE. -/
theorem site_later (sized : Sized p.journal) : Later p.journal (Talk.mk p (.created q)).site ∧
    Sized (Talk.mk p (.created q)).site ∧ ∀ c, c ≠ p.env.owner → c ≠ (Talk.mk p (.created q)).fresh →
      account c (Talk.mk p (.created q)).site = account c p.journal := by
  refine ⟨⟨rfl,Nat.le_refl _,⟨fun a h => ?_,fun _ _ h => h⟩,fun _ _ => rfl⟩,sized,fun c foreign other => ?_⟩
  · unfold Talk.site LocalCreate.attempt Journal.touch
    dsimp only
    rw [h,Bool.or_true]
  · unfold account Talk.site LocalCreate.attempt
    simp only [ite_eq_right foreign,ite_eq_right other]
    rfl

/-- A CREATE with the initcode of a package that did not fail. The new contract has code, and a
    transaction makes the same one. -/
theorem Adopts.made (cert : Certificate cs) (safe : ¬ Collides H (risk cs) asked) {D : Child} {data : Bytes}
    {value : Nat} (adopts : Adopts cs p q D data value) (act : LocalCreate.step p = .next q)
    (asks : ∀ b ∈ (moveCreate p).asked H, b ∈ asked) (fit : Fit p)
    (ticks : ∀ C ∈ cs, C.package.Ticks (blockTime p.journal)) (alive : p.journal.ledger.code p.env.owner ≠ [])
    (made : ¬ (raised p q).Fails) :
    q.journal.ledger.code (Talk.mk p (.created q)).fresh ≠ [] ∧ p.env.readOnly = false ∧
      ∃ o : Order, o.world = (Talk.mk p (.created q)).site ∧ o.me = (Talk.mk p (.created q)).fresh ∧ o.data = data ∧
        o.Lawful ∧ (∀ b ∈ (birthGame o (D.package.initcode D.init o)).asked H, b ∈ asked) ∧
        birth o (D.package.initcode D.init o) = some (.created q.journal) := by
  obtain ⟨raises,_,same⟩ := (cert.creation D adopts.known).raises
    (fun h => safe (wider (le_risk adopts.known) h)) fit alive rfl adopts.clean adopts.odd
    adopts.creates act adopts.makes (ticks D adopts.known) asks
  refine ⟨?_,same made⟩
  have made : ¬ ((Talk.mk p (.created q)).reply (.create "" [] [] 0)).Fails := made
  revert raises made
  generalize (Talk.mk p (.created q)).reply (.create "" [] [] 0) = answer
  intro raises made
  cases raises with
  | barred | short | failed => exact absurd trivial made
  | done r flow ready =>
    change (account _ (Talk.mk p (.created q)).after).code ≠ []
    exact ready.code.solid (cert.code D adopts.known)

/-- Whoever executes an instruction has code. -/
theorem Proper.living (h : Proper r p) (act : LocalCreate.step p = .next q) : p.journal.ledger.code p.env.owner ≠ [] :=
  h.alive.resolve_right fun none_ => by
    obtain ⟨e,left,stop⟩ := empty_halts none_
    rw [stop] at act; contradiction

/-! How our contracts become more, one step at a time. -/

theorem Grown.adopt {ms : List Talk} {s : Ours} {D : Child} {data : Bytes} {value : Nat} (adopts : Adopts cs p q D data value)
    (act : LocalCreate.step p = .next q) (made : ¬ (raised p q).Fails)
    (grown : Grown cs (((Talk.mk p (.created q)).fresh,D) :: r) q.journal ms s a) :
    Grown cs r p.journal (note p q ++ ms) s a := by
  have empty := raised_empty adopts.creates act made
  refine ⟨fun c E h => ?_,grown.solid,fun c E h => grown.kept c E (List.mem_cons_of_mem _ h),fun ok => ?_⟩
  · rcases grown.fresh c E h with h | h
    · rcases List.mem_cons.mp h with e | h
      · cases e; exact .inr empty
      · exact .inl h
    · exact .inr ((Later.next act).empty h)
  · refine .append (fun p' q' m _ _ => ?_) (grown.born ok)
    obtain ⟨rfl,rfl⟩ := note_created m
    exact ⟨D,data,value,adopts,grown.kept _ _ (List.mem_cons_self ..)⟩

theorem Grown.plain {ms : List Talk} {s : Ours} (act : LocalCreate.step p = .next q)
    (none_ : (∃ D data value, Adopts cs p q D data value) → (raised p q).Fails)
    (grown : Grown cs r q.journal ms s a) : Grown cs r p.journal (note p q ++ ms) s a :=
  ⟨fun c E h => (grown.fresh c E h).imp_right (Later.next act).empty,grown.solid,grown.kept,fun ok =>
    .append (fun p' q' m x made => by
      obtain ⟨rfl,rfl⟩ := note_created m
      exact absurd (none_ x) made) (grown.born ok)⟩

theorem Grown.call {ms ms' : List Talk} {s u : Ours} (act : step p = .enter t)
    (later : Later p.journal (resume t b).journal) (grown : Grown cs r t.entry ms s b)
    (more : Grown cs (if b.exit.success = true then s else r) (resume t b).journal ms' u a) :
    Grown cs r p.journal ((if b.exit.success = true then ms else []) ++ ms') u a := by
  have code := child_code act
  refine ⟨fun c C m => ?_,more.solid,fun c C m => more.kept c C (by
    split
    · exact grown.kept c C m
    · exact m),fun ok => .append ?_ (more.born ok)⟩
  · rcases more.fresh c C m with m | e
    · split at m
      · exact (grown.fresh c C m).imp_right fun e => by rw [← code]; exact e
      · exact .inl m
    · exact .inr (later.empty e)
  · split
    next good =>
      refine (grown.born good).more fun x m => more.kept x.1 x.2 ?_
      rw [ite_eq_left good]; exact m
    · exact .nil

omit H in
/-- Our contracts have code after a call. -/
theorem Grown.after {ms : List Talk} {s : Ours} (solid : Solid r p.journal) (later : Later p.journal (resume t b).journal)
    (back : b.exit.success = true → Later b.pending (resume t b).journal) (grown : Grown cs r t.entry ms s b) :
    Solid (if b.exit.success = true then s else r) (resume t b).journal := fun c C m => by
  split at m
  next ok => exact (grown.solid ok).later (back ok) c C m
  · exact solid.later later c C m

/-- Some contracts of ours fit any run, also one that no history of ours explains. -/
theorem Runs.grown {ms : List Talk} (cert : Certificate cs) (safe : ¬ Collides H (risk cs) asked)
    (run : Runs asked entry p a ms) : ∀ r, Fit p → Sized p.journal → (∀ C ∈ cs, C.package.Ticks (blockTime p.journal)) →
      Solid r p.journal → Proper [] p → ∃ s, Grown cs r p.journal ms s a := by
  induction run with
  | @halt entry p e left act =>
    refine fun r _ _ _ solid _ => ⟨r,fun _ _ m => .inl m,fun ok => ?_,fun _ _ m => m,fun _ => .nil⟩
    have ok : e.success = true := ok
    rw [close,ite_eq_left ok]; exact solid
  | @next entry p q a ms act asks _ ih =>
    intro r fit sized ticks solid proper
    have later := Later.next act
    have go := fun r solid => ih r (top_fit fit act) (top_sized act sized) (by rw [later.time]; exact ticks) solid (proper.next act)
    by_cases ours : (∃ D data value, Adopts cs p q D data value) ∧ ¬ (raised p q).Fails
    · obtain ⟨⟨D,data,value,adopts⟩,made⟩ := ours
      obtain ⟨s,grown⟩ := go (((Talk.mk p (.created q)).fresh,D) :: r) fun c E h => by
        rcases List.mem_cons.mp h with e | h
        · cases e; exact (adopts.made cert safe act asks fit ticks (proper.living act) made).1
        · exact solid.later later c E h
      exact ⟨s,grown.adopt adopts act made⟩
    · obtain ⟨s,grown⟩ := go r (solid.later later)
      exact ⟨s,grown.plain act fun x => Decidable.not_not.mp fun made => ours ⟨x,made⟩⟩
  | enter act one _ inner outer =>
    intro r fit sized ticks solid proper
    have go := top_enter act
    have ended := one.ending (fit.enter go).start (enter_sized go sized)
    have ⟨fit',sized',later,back⟩ := ended.answer go fit sized
    have ⟨inside,_⟩ := Later.enter go
    obtain ⟨s,grown⟩ := inner r (fit.enter go).start (enter_sized go sized) (fun C h => Eq.mpr (congrArg C.package.Ticks inside.time) (ticks C h))
      (solid.later inside) (proper.start act fun _ m => absurd m List.not_mem_nil)
    obtain ⟨u,more⟩ := outer _ fit' sized' (by rw [later.time]; exact ticks) (grown.after solid later back) (proper.resume act later)
    exact ⟨u,grown.call go later more⟩

theorem Explains.next {ms : List Talk} (cert : Certificate cs) (safe : ¬ Collides H (risk cs) asked) (fit : Fit p)
    (ticks : ∀ C ∈ cs, C.package.Ticks (blockTime p.journal))
    (solid : Solid r p.journal) (proper : Proper r p) (sized : Sized p.journal)
    (act : LocalCreate.step p = .next q) (asks : ∀ b ∈ (moveCreate p).asked H, b ∈ asked)
    (rest : ∀ r, Solid r q.journal → Proper r q → Explains cs asked entry q a ms r) :
    Explains cs asked entry p a (note p q ++ ms) r := by
  have later := Later.next act
  have proper' := proper.next act
  have owner := (top_stays act).1
  have alive := proper.living act
  -- With a new contract of ours the rest goes on as before.
  have after {D : Child} {data : Bytes} {value : Nat} (adopts : Adopts cs p q D data value) (made : ¬ (raised p q).Fails) :
      Explains cs asked entry q a ms (((Talk.mk p (.created q)).fresh,D) :: r) := by
    refine rest _ (fun c E h => ?_) (proper'.grow (k := p.journal) (by rw [owner]; exact alive) fun c E h => ?_)
    · rcases List.mem_cons.mp h with e | h
      · cases e; exact (adopts.made cert safe act asks fit ticks alive made).1
      · exact solid.later later c E h
    · rcases List.mem_cons.mp h with e | h
      · cases e; exact .inr (raised_empty adopts.creates act made)
      · exact .inl h
  constructor
  · intro C m
    have m' : (q.env.owner,C) ∈ r := owner ▸ m
    by_cases ours : ∃ D data value, Adopts cs p q D data value
    · obtain ⟨D,args,value,adopts⟩ := ours
      obtain ⟨l,vs,x,s,run,grown,full,names⟩ : ∃ l vs x s, Own cs asked entry
          (if (raised p q).Fails then r else ((Talk.mk p (.created q)).fresh,D) :: r) q l vs x a s ∧
          Grown cs r p.journal (note p q ++ ms) s a ∧ Complete cs l ∧ Names cs l vs := by
        split
        next failed =>
          obtain ⟨l,vs,x,s,run,grown,more⟩ := (rest r (solid.later later) proper').own C m'
          exact ⟨l,vs,x,s,run,grown.plain act fun _ => failed,more⟩
        next made =>
          obtain ⟨l,vs,x,s,run,grown,more⟩ := (after adopts made).own C (List.mem_cons_of_mem _ m')
          exact ⟨l,vs,x,s,run,grown.adopt adopts act made,more⟩
      refine ⟨_,_,x,s,.adopt adopts act asks run,grown,fun v h => ?_,fun p' q' h a => ?_⟩
      · rcases List.mem_cons.mp h with h | h
        · cases h
        · exact (full v h).more fun _ => List.mem_cons_of_mem _
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨rfl,rfl⟩ := note_created h
          exact ⟨D,args,value,List.mem_cons_self ..⟩
        · exact (names.more fun _ => List.mem_cons_of_mem _) p' q' h a
    · obtain ⟨l,vs,x,s,run,grown,full,names⟩ := (rest r (solid.later later) proper').own C m'
      refine ⟨_,_,x,s,.next act asks run,grown.plain act fun x => absurd x ours,full,fun p' q' h a => ?_⟩
      rcases List.mem_append.mp h with h | h
      · obtain ⟨rfl,rfl⟩ := note_created h
        exact absurd a ours
      · exact names p' q' h a
  · intro out
    by_cases ours : (∃ D data value, Adopts cs p q D data value) ∧ ¬ (raised p q).Fails
    · -- Other code creates one of our contracts.
      obtain ⟨⟨D,data,value,adopts⟩,made⟩ := ours
      obtain ⟨_,writes,o,world,me,_,lawful,asks',born⟩ := adopts.made cert safe act asks fit ticks alive made
      have empty := raised_empty adopts.creates act made
      obtain ⟨before,sized',alike⟩ := site_later (q := q) sized
      obtain ⟨l,w,steps,ends,grown,full⟩ := (after adopts made).other fun C m => by
        rw [owner] at m
        rcases List.mem_cons.mp m with e | m
        · exact alive ((Prod.mk.inj e).1 ▸ empty)
        · exact out C m
      refine ⟨_,w,.create (C := D) (o := o) ⟨adopts.known,writes,?_,lawful⟩ asks' (l := l) ?_,ends,
        grown.adopt adopts act made,fun v h => ?_⟩
      · rw [world]
        exact before.drift sized' fun c C m => alike c (fun e => out C (e ▸ m)) fun e => solid c C m (e ▸ empty)
      · rw [born]
        change Steps cs asked _ ⟨q.journal,(o.me,D) :: r⟩ l w
        rw [me]
        exact steps.lower fun ro => (still_next ro act).1
      · rcases List.mem_cons.mp h with h | h
        · cases h
        · exact (full v h).more fun _ => List.mem_cons_of_mem _
    · obtain ⟨l,w,steps,ends,grown,full⟩ := (rest r (solid.later later) proper').other (owner ▸ out)
      exact ⟨l,w,.drift (later.drift (top_sized act sized) fun c C m => (top_foreign (fun e => out C (e ▸ m)) (solid c C m) act).1)
        (steps.lower fun ro => (still_next ro act).1),ends,
        grown.plain act fun x => Decidable.not_not.mp fun made => ours ⟨x,made⟩,full⟩

/-- A frame as a whole. -/
theorem Explains.called {ms : List Talk} (x : Explains cs asked j (start j f) a ms r) (fin : Ending j (start j f) a)
    (routed : ∀ C, (f.owner,C) ∈ r → f.codeAt = f.owner) :
    ∃ l s, Called cs asked r j f l a s ∧ Grown cs r j ms s a ∧ Complete cs l := by
  by_cases ours : ∃ C, (f.owner,C) ∈ r
  · obtain ⟨C,m⟩ := ours
    obtain ⟨l,vs,x,s,run,grown,full,names⟩ := x.own C m
    refine ⟨_,s,.ours m (routed C m) run,grown,fun v h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact (full v h).more fun _ => List.mem_append_left _
    · cases List.mem_singleton.mp h
      exact names.more fun _ => List.mem_append_left _
  · have out : ∀ C, (f.owner,C) ∉ r := fun C m => ours ⟨C,m⟩
    obtain ⟨l,w,steps,ends,grown,full⟩ := x.other out
    refine ⟨l,w.ours,.others out steps ?_ fin.gas fin.size,grown,full⟩
    split
    next ok => exact ends ok
    next no => exact fin.bad (Bool.eq_false_iff.mpr no)

omit H in
/-- A static call of our contract from outside carries no ether. -/
theorem enter_free [Hash] (ro : p.env.readOnly = true) (h : step p = .enter t) (foreign : t.child.owner ≠ p.env.owner) :
    t.child.value = 0 := by
  have route := (entered (entered_step h)).dispatch
  unfold Frame.child at route
  split at route
  next n _ =>
    split at route <;> try contradiction
    next free =>
    rw [← Option.some.inj route]
    rw [ro] at free
    simpa using free
  · rw [← Option.some.inj route]
  · rw [← Option.some.inj route] at foreign; exact absurd rfl foreign

/-- Our contracts after a call of other code. -/
theorem resume_alike (act : step p = .enter t) {c : Address} (foreign : p.env.owner ≠ c) :
    account c (resume t b).journal = if b.exit.success = true then account c b.pending else account c p.journal := by
  rw [account_resume,(foreign_enter foreign act).2.2.1]

theorem Explains.enter {ms ms' : List Talk} (solid : Solid r p.journal) (proper : Proper r p) (fit : Fit p) (sized : Sized p.journal)
    (act : LocalCreate.step p = .enter t)
    (any : ∃ s, Grown cs r p.journal ((if b.exit.success = true then ms else []) ++ ms') s a) (ended : Ending t.entry (start t.entry t.child) b)
    (child : ∀ r, Solid r t.entry → Proper r (start t.entry t.child) → Explains cs asked t.entry (start t.entry t.child) b ms r)
    (rest : ∀ r, Solid r (resume t b).journal → Proper r (resume t b) → Explains cs asked entry (resume t b) a ms' r) :
    Explains cs asked entry p a ((if b.exit.success = true then ms else []) ++ ms') r := by
  have go := top_enter act
  have ⟨inside,paused⟩ := Later.enter go
  have ⟨_,sized',later,back⟩ := ended.answer go fit sized
  have owner := (enter_stays (b := b) go).1
  have code := child_code go
  have alive := proper.solid act
  -- The contracts after the call, and what the rest of the frame does with them.
  have after {s : Ours} (grown : Grown cs r t.entry ms s b) :
      Explains cs asked entry (resume t b) a ms' (if b.exit.success = true then s else r) := by
    refine rest _ (grown.after solid later back) ((proper.resume act later).grow (k := p.journal) (by rw [owner]; exact alive)
      fun c C m => ?_)
    split at m
    · exact (grown.fresh c C m).imp_right fun e => by rw [← code]; exact e
    · exact .inl m
  constructor
  · intro C m
    by_cases bad : ∃ D, (t.child.owner,D) ∈ r ∧ t.child.codeAt ≠ t.child.owner
    · obtain ⟨D,ours,bad⟩ := bad
      obtain ⟨s,grown⟩ := any
      exact ⟨[],[],false,s,.lost (.inr ⟨t,D,act,ours,bad⟩) a,grown,.nil,fun _ _ m => absurd m List.not_mem_nil⟩
    · have routed : ∀ D, (t.child.owner,D) ∈ r → t.child.codeAt = t.child.owner :=
        fun D m => Decidable.not_not.mp fun ne => bad ⟨D,m,ne⟩
      obtain ⟨l,s,call,grown,full⟩ := (child r (solid.later inside) (proper.start act routed)).called ended routed
      have next := after grown
      obtain ⟨l',vs,x,u,run,more,full',names⟩ := next.own C (by
        rw [owner]; split
        · exact grown.kept _ C m
        · exact m)
      have same : (settle ⟨t.entry,r⟩ s b).ours = if b.exit.success = true then s else r := by
        unfold settle; split <;> rfl
      refine ⟨_,_,x,u,.call act call (same ▸ run),grown.call go later more,full.append full',fun p' q' h a => ?_⟩
      rcases List.mem_cons.mp h with h | h
      · cases h
      · exact (names.more fun _ => List.mem_append_right _) p' q' h a
  · intro out
    have foreign (c C) (m : (c,C) ∈ r) : p.env.owner ≠ c := fun e => out C (e ▸ m)
    have static (ro : p.env.readOnly = true) := still_enter ro go
    have ro' (ro : p.env.readOnly = true) : (resume t b).env.readOnly = true := (static ro).2.2.1
    have routed : ∀ D, (t.child.owner,D) ∈ r → t.child.codeAt = t.child.owner := fun D m =>
      (enter_code go).resolve_left fun e => out D (e ▸ m)
    -- The rest of the frame, from the world that the call leaves behind.
    have finish {s : Ours} (grown : Grown cs r t.entry ms s b) : ∃ l w,
        Steps cs asked p.env.readOnly (if b.exit.success = true then ⟨b.pending,s⟩ else ⟨p.journal,r⟩) l w ∧
        (a.exit.success = true → a.pending = w.state) ∧
        Grown cs r p.journal ((if b.exit.success = true then ms else []) ++ ms') w.ours a ∧ Complete cs l := by
      obtain ⟨l,w,steps,ends,more,full⟩ := (after grown).other fun C m => by
        rw [owner] at m
        split at m
        · rcases grown.fresh _ C m with m | e
          · exact out C m
          · exact alive (by rw [← code]; exact e)
        · exact out C m
      refine ⟨l,w,?_,ends,grown.call go later more,full⟩
      have steps := steps.lower ro'
      split at steps
      next ok =>
        rw [ite_eq_left ok]
        have back := back ok
        refine .drift (.same (fun c C m => ?_) back.time back.ether back.warm back.stays sized') steps
        rw [resume_alike go,ite_eq_left ok]
        rcases grown.fresh c C m with m | e
        · exact foreign c C m
        · exact fun same => alive (by rw [same,← code]; exact e)
      next no =>
        rw [ite_eq_right no]
        refine .drift (later.drift sized' fun c C m => ?_) steps
        rw [resume_alike go (foreign c C m),ite_eq_right no]
    by_cases ours : ∃ C, (t.child.owner,C) ∈ r
    · obtain ⟨C,m⟩ := ours
      obtain ⟨l,s,call,grown,full⟩ := (child r (solid.later inside) (proper.start act routed)).called ended routed
      obtain ⟨l',w,steps,ends,more,full'⟩ := finish grown
      have apart := (foreign _ C m).symm
      refine ⟨l ++ l',w,.enter ⟨m,routed C m,fun ro => ⟨(static ro).1,enter_free ro go apart⟩,
        fun c D m => enter_paid (foreign c D m) go,inside.time,inside.ether,inside.warm,inside.stays,enter_sized go sized,
        fit.enter go⟩ call ?_,ends,more,full.append full'⟩
      unfold settle
      exact steps
    · have none_ : ∀ C, (t.child.owner,C) ∉ r := fun C m => ours ⟨C,m⟩
      obtain ⟨l,w,steps,ends,grown,full⟩ := (child r (solid.later inside) (proper.start act routed)).other none_
      obtain ⟨l',v,rest,ends',more,full'⟩ := finish grown
      have pays : Drift p.env.readOnly ⟨p.journal,r⟩ t.entry := inside.drift (enter_sized go sized) fun c C m => by
        rw [enter_paid (foreign c C m) go,ite_eq_right fun e : c = t.child.owner => none_ C (e ▸ m)]; rfl
      have inner : Steps cs asked p.env.readOnly ⟨p.journal,r⟩ l w := .drift pays (steps.lower fun ro => (static ro).1)
      refine ⟨l ++ l',v,?_,ends',more,full.append full'⟩
      split at rest
      next ok => rw [ends ok] at rest; exact inner.trans rest
      next no => exact .undone inner rest

/-- Every run of the machine from a world with our contracts is one of the
    possible histories of these contracts. -/
theorem Runs.explains {ms : List Talk} (cert : Certificate cs) (safe : ¬ Collides H (risk cs) asked)
    (run : Runs asked entry p a ms) : ∀ r, Fit p → Sized p.journal → (∀ C ∈ cs, C.package.Ticks (blockTime p.journal)) →
      Solid r p.journal → Proper r p → Explains cs asked entry p a ms r := by
  induction run with
  | halt act => exact fun r _ _ _ solid _ => .halt solid act
  | next act asks _ ih =>
    intro r fit sized ticks solid proper
    exact .next cert safe fit ticks solid proper sized act asks fun r => ih r (top_fit fit act) (top_sized act sized)
      (by rw [(Later.next act).time]; exact ticks)
  | enter act one two inner outer =>
    intro r fit sized ticks solid proper
    have go := top_enter act
    have ended := one.ending (fit.enter go).start (enter_sized go sized)
    have ⟨fit',sized',later,_⟩ := ended.answer go fit sized
    exact .enter solid proper fit sized act
      ((Runs.enter act one two).grown cert safe r fit sized ticks solid ⟨fun _ m => absurd m List.not_mem_nil,proper.alive⟩) ended
      (fun r => inner r (fit.enter go).start (enter_sized go sized) (fun C h => Eq.mpr (congrArg C.package.Ticks (Later.enter go).1.time) (ticks C h)))
      (fun r => outer r fit' sized' (by rw [later.time]; exact ticks))

/-! ### The machines that exist already -/

/-- `LocalCreate.drive` and all that it hashes. -/
theorem Runs.of_drive {n : Nat} (done : LocalCreate.drive entry n p = some a)
    (known : ∀ b ∈ (followCreate entry n p).asked H, b ∈ asked)
    (calls : ∀ {t : Call} {b : Outcome}, Execution.run t.entry t.child = some b →
      (∀ x ∈ (runGame t.entry t.child).asked H, x ∈ asked) → ∃ ms, Runs asked t.entry (start t.entry t.child) b ms) :
    ∃ ms, Runs asked entry p a ms := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [LocalCreate.drive] at done
    rw [followCreate,Game.asked_bind,moveCreate_eval] at known
    cases act : LocalCreate.step p with
    | unsupported => rw [act] at done; contradiction
    | halt e left => rw [act] at done; cases done; exact ⟨_,.halt act⟩
    | next q =>
      rw [act] at done known
      have ⟨_,rest⟩ := ih done fun b m => known b (List.mem_append_right _ m)
      exact ⟨_,.next act (fun b m => known b (List.mem_append_left _ m)) rest⟩
    | enter t =>
      rw [act] at done known
      dsimp only at done known
      rw [Game.asked_bind,runGame_eval] at known
      cases ran : Execution.run t.entry t.child with
      | none => rw [ran] at done; contradiction
      | some b =>
        rw [ran] at done known
        have ⟨_,child⟩ := calls ran fun x m => known x (List.mem_append_right _ (List.mem_append_left _ m))
        have ⟨_,rest⟩ := ih done fun x m => known x (List.mem_append_right _ (List.mem_append_right _ m))
        exact ⟨_,.enter act child rest⟩

/-- The machine without CREATE. -/
theorem Runs.of_eval (n : Nat) : ∀ {entry : State} {p : Process} {a : Outcome}, p.env.gas < n → eval entry p = some a →
    (∀ x ∈ hashed entry p, x ∈ asked) → ∃ ms, Runs asked entry p a ms := by
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro entry p a low done known
    cases act : step p with
    | unsupported => rw [eval,drive,act] at done; contradiction
    | halt e left =>
      rw [eval,drive,act] at done; cases done
      exact ⟨_,.halt ((step_known (by rw [act]; nofun)).trans act)⟩
    | next q =>
      have less := next_lt act
      rw [eval_next act] at done
      have plain : ¬ Creates p := fun c => by rw [step_create c] at act; contradiction
      have ⟨_,rest⟩ := ih (by omega) done fun x m => known x (hashed_next act less x m)
      refine ⟨_,.next ((step_plain plain).trans act) (fun b m => ?_) rest⟩
      unfold Creates at plain
      rw [moveCreate,ite_eq_right plain,move_asked] at m
      cases asks : question p with
      | none => rw [asks] at m; cases m
      | some c => rw [asks] at m; cases List.mem_singleton.mp m; exact known _ (hashed_here asks)
    | enter t =>
      have came := entered_step act
      rw [eval_enter came] at done
      cases ran : Execution.run t.entry t.child with
      | none => rw [ran] at done; contradiction
      | some b =>
        rw [ran] at done
        have cheap := child_gas came
        have less : (resume t b).env.gas < p.env.gas := decrease came (a := b) (metered ran)
        have ⟨_,child⟩ := ih (by change t.child.gas < n; omega) (run_eval ran) fun x m =>
          known x (hashed_child act (run_native ran) cheap x m)
        have ⟨_,rest⟩ := ih (by omega) done fun x m => known x (hashed_resume act ran cheap less x m)
        exact ⟨_,.enter ((step_known (by rw [act]; nofun)).trans act) child rest⟩

/-- The interpreter of this project, for a transaction whose first frame may create contracts. -/
theorem Runs.of_run (ran : LocalCreate.run j f = some a) (known : ∀ b ∈ (factoryGame j f).asked H, b ∈ asked) :
    ∃ ms, Runs asked j (start j f) a ms := by
  unfold LocalCreate.run at ran
  unfold factoryGame at known
  split at ran
  · contradiction
  next native =>
  rw [ite_eq_right native] at known
  refine Runs.of_drive ran known fun {t b} ran sub => Runs.of_eval _ (Nat.lt_succ_self _) (run_eval ran) ?_
  unfold runGame at sub
  rw [ite_eq_right (by rw [run_native ran]; nofun)] at sub
  exact sub

/-! ### Transactions

Here everything is concrete except what happens between two transactions. -/

/-- Between two transactions a new block may begin, and other accounts can do
    what they like. No contract changes. -/
structure Pause (cs : List Child) (j k : State) : Prop where
  code : ∀ c, j.ledger.code c ≠ [] → k.ledger.code c = j.ledger.code c
  storage : k.ledger.state.current = j.ledger.state.current
  transient : k.ledger.state.transient = j.ledger.state.transient ∨ k.ledger.state.transient = fun _ _ => 0
  ether : supply k.ledger.balance < modulus
  sized : Sized k
  ticks : ∀ C ∈ cs, C.package.Ticks (blockTime k)

/-- An ordinary transaction. Its sender has no code and pays the value. -/
structure Sent (k : State) (f : Frame) : Prop where
  sender : k.ledger.code f.sender = []
  code : f.codeAt = f.owner
  funds : f.value ≤ k.ledger.balance f.sender
  /-- A premise about the world outside: a transaction has at most 2^35 gas. Ethereum allows 2^24. -/
  gas : f.gas ≤ allowance k.depth
  /-- Another one: each byte costs the sender at least 4 gas. -/
  size : f.data.length < 2^64

/-- The world in which its first frame starts. -/
def Sent.world (k : State) (f : Frame) : State := {k with ledger := k.ledger.transfer f.sender f.owner f.value}

/-- Transactions of the machine: calls of anything, and creations from the
    initcode of a package. The list has the creations by any code that were not undone. -/
inductive Mined (cs : List Child) (asked : List Bytes) : State → State → List Talk → Prop
  | done (j : State) : Mined cs asked j j []
  | call {j k z : State} {f : Frame} {a : Outcome} {ms ms' : List Talk} (pause : Pause cs j k) (sent : Sent k f)
      (run : Runs asked (Sent.world k f) (start (Sent.world k f) f) a ms)
      (rest : Mined cs asked (if a.exit.success = true then a.pending else k) z ms') :
      Mined cs asked j z ((if a.exit.success = true then ms else []) ++ ms')
  | create {j z : State} {C : Child} {o : Order} {ms : List Talk} (known : C ∈ cs) (pause : Pause cs j o.world) (lawful : o.Lawful)
      (asks : ∀ b ∈ (birthGame o (C.package.initcode C.init o)).asked H, b ∈ asked)
      (rest : Mined cs asked (founded o C [] (birth o (C.package.initcode C.init o))).state z ms) : Mined cs asked j z ms

omit H in
theorem Pause.opens (x : Pause cs j k) (solid : Solid r j) : Opens cs ⟨j,r⟩ k :=
  ⟨fun c C m => x.code c (solid c C m),fun c _ _ => congrFun x.storage c,
    fun c _ _ => x.transient.imp (congrFun · c) (congrFun · c),x.ether,x.sized,x.ticks⟩

omit H in
theorem Pause.solid (x : Pause cs j k) (solid : Solid r j) : Solid r k := fun c C m => by
  rw [x.code c (solid c C m)]; exact solid c C m

omit H in
theorem Drift.stay (sized : Sized k) : Drift static ⟨k,r⟩ k := .same (fun _ _ _ => rfl) rfl (Nat.le_refl _) (.refl _) (fun _ h => h) sized

omit H in
theorem Sent.pays {c : Address} (ne : c ≠ f.sender) :
    account c (Sent.world k f) = (account c k).credit (if c = f.owner then f.value else 0) := by
  unfold Sent.world Ledger.transfer
  by_cases still : f.value = 0 ∨ f.sender = f.owner
  · rw [ite_eq_left still]
    have none_ : (if c = f.owner then f.value else 0) = 0 := by
      split
      next to => exact still.resolve_right fun e => ne (to.trans e.symm)
      · rfl
    rw [none_]; rfl
  · rw [ite_eq_right still]
    simp only [account,blockTime,Account.credit,ite_eq_right ne]
    split
    next to => rw [← to]
    · rfl

/-- One transaction. -/
theorem Sent.explained {ms : List Talk} (cert : Certificate cs) (safe : ¬ Collides H (risk cs) asked)
    (ticks : ∀ C ∈ cs, C.package.Ticks (blockTime k)) (sent : Sent k f) (ether : supply k.ledger.balance < modulus) (sized : Sized k)
    (solid : Solid r k) (run : Runs asked (Sent.world k f) (start (Sent.world k f) f) a ms) :
    ∃ l s, Steps cs asked false ⟨k,r⟩ l (if a.exit.success = true then ⟨a.pending,s⟩ else ⟨k,r⟩) ∧ Complete cs l ∧
      (a.exit.success = true → Solid s a.pending ∧ Sized a.pending ∧ (∀ c C, (c,C) ∈ r → (c,C) ∈ s) ∧ Born cs ms s) := by
  have same : supply (Sent.world k f).ledger.balance = supply k.ledger.balance := supply_transfer _ sent.funds
  have codes : (Sent.world k f).ledger.code = k.ledger.code := (transfer_only _ _ _ _).2
  have states : (Sent.world k f).ledger.state = k.ledger.state := (transfer_only _ _ _ _).1
  have sane : Sane (Sent.world k f) f :=
    ⟨same ▸ ether,sent.gas,Nat.lt_of_le_of_lt (Nat.le_trans sent.funds (le_supply _ _)) ether,sent.size⟩
  have sized' : Sized (Sent.world k f) := fun c => by rw [codes]; exact sized c
  have solid' : Solid r (Sent.world k f) := fun c C m => by rw [codes]; exact solid c C m
  have proper : Proper r (start (Sent.world k f) f) := by
    refine ⟨fun _ _ => sent.code,?_⟩
    by_cases none_ : (Sent.world k f).ledger.code f.owner = []
    · refine .inr ?_
      change (Sent.world k f).ledger.code f.codeAt = []
      rw [sent.code]; exact none_
    · exact .inl none_
  have fin := run.ending sane.start sized'
  have time : blockTime (Sent.world k f) = blockTime k := by unfold blockTime; rw [states]
  have x := run.explains cert safe r sane.start sized' (fun C h => Eq.mpr (congrArg C.package.Ticks time) (ticks C h)) solid' proper
  have warm : Warmer k (Sent.world k f) := ⟨fun _ h => h,fun _ _ h => h⟩
  have settled : CodeStays k (Sent.world k f) := fun c h => by rw [codes]; exact h
  have apart (c C) (m : (c,C) ∈ r) : c ≠ f.sender := fun e => solid c C m (e ▸ sent.sender)
  have ends {s : Ours} (grown : Grown cs r (start (Sent.world k f) f).journal ms s a) (ok : a.exit.success = true) :
      Solid s a.pending ∧ Sized a.pending ∧ (∀ c C, (c,C) ∈ r → (c,C) ∈ s) ∧ Born cs ms s :=
    ⟨grown.solid ok,(fin.good ok).2,grown.kept,grown.born ok⟩
  by_cases ours : ∃ C, (f.owner,C) ∈ r
  · obtain ⟨C,m⟩ := ours
    have ⟨l,s,call,grown,full⟩ := x.called fin fun _ _ => sent.code
    refine ⟨l ++ [],s,.enter ⟨m,sent.code,nofun,fun c D m => Sent.pays (apart c D m),time,Nat.le_of_eq same,warm,settled,sized',sane⟩
      call ?_,full.append .nil,ends grown⟩
    unfold settle; exact .done _
  · have none_ : ∀ C, (f.owner,C) ∉ r := fun C m => ours ⟨C,m⟩
    have ⟨l,w,steps,done,grown,full⟩ := x.other none_
    have moves : Steps cs asked false ⟨k,r⟩ l w := by
      refine .drift (.same (fun c C m => ?_) time (Nat.le_of_eq same) warm settled sized') steps.freely
      rw [Sent.pays (apart c C m),ite_eq_right fun e : c = f.owner => none_ C (e ▸ m)]; rfl
    refine ⟨l ++ [],w.ours,?_,full.append .nil,ends grown⟩
    split
    next ok => rw [done ok]; exact moves.trans (.done _)
    next no => exact .undone moves (.done _)

/-- Every sequence of transactions on the machine is a history. -/
theorem Mined.history {ms : List Talk} (cert : Certificate cs) (safe : ¬ Collides H (risk cs) asked) (run : Mined cs asked j k ms) :
    ∀ r, Solid r j → ∃ l s, History cs asked ⟨j,r⟩ l ⟨k,s⟩ ∧ Complete cs l ∧ (∀ c C, (c,C) ∈ r → (c,C) ∈ s) ∧ Born cs ms s := by
  induction run with
  | done j => exact fun r _ => ⟨[],r,.done _,.nil,fun _ _ m => m,.nil⟩
  | @call j k z f a ms ms' pause sent run rest ih =>
    intro r solid
    have ⟨l,s,steps,full,ends⟩ := sent.explained cert safe pause.ticks pause.ether pause.sized (pause.solid solid) run
    split at steps
    next ok =>
      rw [ite_eq_left ok] at ih
      have ⟨solid',_,kept,born⟩ := ends ok
      have ⟨l',u,more,full',kept',born'⟩ := ih s solid'
      rw [ite_eq_left ok]
      exact ⟨_,u,.next (pause.opens solid) steps more,full.append full',fun c C m => kept' c C (kept c C m),
        (born.more fun x m => kept' x.1 x.2 m).append born'⟩
    next no =>
      rw [ite_eq_right no] at ih
      have ⟨l',u,more,full',kept,born⟩ := ih r (pause.solid solid)
      rw [ite_eq_right no]
      exact ⟨_,u,.next (pause.opens solid) steps more,full.append full',kept,born⟩
  | @create j z C o ms known pause lawful asks rest ih =>
    intro r solid
    have old := pause.solid solid
    obtain ⟨b,made,begins⟩ := (cert.creation C known).creates lawful (pause.ticks C known) asks
      fun h => safe (wider (le_risk known) h)
    have ⟨s,shape,solid',old_⟩ : ∃ s, founded o C r (birth o (C.package.initcode C.init o)) =
        ⟨(founded o C [] (birth o (C.package.initcode C.init o))).state,s⟩ ∧
        Solid s (founded o C [] (birth o (C.package.initcode C.init o))).state ∧ ∀ c D, (c,D) ∈ r → (c,D) ∈ s := by
      rw [made]
      cases begins with
      | invalid | long | short | failed => exact ⟨r,rfl,old,fun _ _ m => m⟩
      | done k _ flow logs ready =>
        refine ⟨(o.me,C) :: r,rfl,fun c D m => ?_,fun _ _ => List.mem_cons_of_mem _⟩
        change k.ledger.code c ≠ []
        rcases List.mem_cons.mp m with e | m
        · cases e
          exact ready.code.solid (cert.code C known)
        · have ⟨others,_⟩ := birth_world (cert.alone C known) lawful made
          rw [(others c fun e => old c D m (e ▸ lawful.code)).1]; exact old c D m
    have ⟨l,u,more,full,kept,born⟩ := ih s solid'
    refine ⟨_,u,.next (pause.opens solid)
      (.create ⟨known,rfl,.stay pause.sized,lawful⟩ asks (.done _)) (by rw [shape]; exact more),.append (fun v m => ?_) full,
      fun c D m => kept c D (old_ c D m),born⟩
    cases List.mem_singleton.mp m

/-- What a certificate says about the machine itself: from any world in which our contracts `r` rest, or none is there, for
    transactions that call any contract or create one of ours. The called contracts can create
    others, if the constructors call and create nothing themselves. The contracts `s` include every
    one that any code created from the initcode of a package, except in calls that failed. This is
    not proved for a foreign constructor that makes calls, nor for a transaction that creates a
    contract of somebody else. -/
theorem Certificate.mined {ms : List Talk} (cert : Certificate cs) {before : List Bytes} {F : Origins} {r : Ours}
    (standing : Standing cs F before ⟨j,r⟩) (sub : ∀ b ∈ before, b ∈ asked)
    (safe : ¬ Collides H (risk cs) asked) (run : Mined cs asked j k ms) :
    ∃ l s, Explained asked l ⟨k,s⟩ F ∧ Complete cs l ∧ Born cs ms s ∧ ∀ c C, (c,C) ∈ r → (c,C) ∈ s :=
  have ⟨l,s,past,full,kept,born⟩ := run.history cert safe r fun a C m => by
    obtain ⟨_,_,_,_,at_⟩ := standing.rests a C m
    rw [show j.ledger.code a = C.package.runtime from at_.code]
    exact cert.code C (standing.known a C m)
  ⟨l,s,cert.exact standing sub past safe,full,born,kept⟩

end
end Hence.Core.Open
