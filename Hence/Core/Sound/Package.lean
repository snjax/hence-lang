import Hence.Core.Sound.Calls
import Hence.Core.Sound.Birth
import Hence.Core.Sound.Newborn
import Hence.Core.Exec.Text
import Hence.Core.Exec.Package
import Hence.Core.Storage.Gas

/-! The theorem a certified package gives, whatever the package is.

`Package.Frames` speaks about one entry into the code, and `Package.Runtime`
proves it for contracts without external calls. Here it is extended to the
creation and to any history of transactions in a world full of hostile
contracts, for every hash without a collision and with the probability that an
adversary finds one. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Execution Storage Sound

/-! ### What is guaranteed -/

/-- A transaction to any contract. The adversary supplies the whole world it
    starts in. Only the account of the contract is not free, see `Follows`.
    The called contract may create others. -/
structure Transaction where
  world : State
  frame : Frame

/-- The time of the block that contains the transaction. -/
def Transaction.time (i : Transaction) : Nat := blockTime i.world

def Transaction.turn : Turn Transaction := fun i _ => factoryGame i.world i.frame

/-- A transaction pays 21000 gas before its frame starts. -/
def Transaction.limit (i : Transaction) : Nat := i.frame.gas + 21000

/-- The transaction starts where `j` left the contract. Its transient storage
    may have been cleared. Nothing is said about other accounts, and about the ether of this one only if it is counted. -/
structure Transaction.Follows (counts : Prop) (me : Address) (i : Transaction) (j : State) : Prop where
  code : i.world.ledger.code me = j.ledger.code me
  storage : i.world.ledger.state.current me = j.ledger.state.current me
  transient : i.world.ledger.state.transient me = j.ledger.state.transient me ∨
    i.world.ledger.state.transient me = fun _ => 0
  /-- Less than `2^256` wei exist, and the gas and the input are machine words. -/
  sane : Sane i.world i.frame
  /-- A transaction executes the code of the account it is sent to, and has paid it before. -/
  routed : Routed me i.world i.frame
  /-- Before the payment of this transaction. The contract sends none itself, see `Open.Opens.keeps`. -/
  ether : counts → j.ledger.balance me ≤ (prior me i.world i.frame).balance

def Lawful [Hash] (counts : Prop) (me : Address) : List Transaction → State → Prop
  | [], _ => True
  | i :: rest, j => i.Follows counts me j ∧ ∀ a, LocalCreate.run i.world i.frame = some a → Lawful counts me rest a.pending

/-- The code may rely on a bound for the block time. Without one this is
    always true. -/
def Package.Timed (P : Package) (txs : List Transaction) : Prop := ∀ i ∈ txs, P.Ticks i.time

/-- A call and every call below it meet the specification of the contract,
    if they enter it. This includes calls that a reverting caller undoes. -/
def Package.Observed (P : Package) [Hash] (asked : List Bytes) (me : Address) (j : State)
    (f : Frame) (a : Outcome) : Prop :=
  let ok : Inspection := fun k g b => Own me g → (P.rules asked me).Meets k g b
  ok j f a ∧ Watched ok j (start j f) a

/-- What one transaction did to a contract in the state `s`. -/
structure Package.Answers (P : Package) [Hash] (asked : List Bytes) (me : Address) (j : State)
    (f : Frame) (a : Outcome) (s t : Spec.State) : Prop where
  /-- A transaction sent to the contract itself returns what is specified. -/
  direct : Own me f → P.Acts asked j f (.idle s) (talks (f.gas+1) (start j f)) a (.idle t)
  /-- So does every call to it from other contracts, at any depth. This
      includes reentry. -/
  nested : ∀ v ∈ talks (f.gas+1) (start j f), ∀ t b, v.result = .called t b →
    P.Observed asked me t.entry t.child b
  /-- If the transaction is sent to another contract, each call that this one
      makes finds the contract in a state that the specification reaches from `s`. -/
  reached : f.owner ≠ me → ∀ v ∈ talks (f.gas+1) (start j f), ∀ t b, v.result = .called t b →
    ∃ u, P.Moves me (blockTime j) none s u ∧ P.At asked (prior me t.entry t.child) (.idle u)
  /-- The state changed by entries of the specification and nothing else. -/
  moves : P.Moves me (blockTime j) none s t
  ready : P.At asked (account me a.pending) (.idle t)

/-- A history. The contract itself always finishes. Execution stops only when
    another contract leaves the supported machine. -/
def Package.Explains (P : Package) [Hash] (asked : List Bytes) (me : Address) :
    List Transaction → Spec.State → Prop
  | [], _ => True
  | i :: rest, s => (Own me i.frame → LocalCreate.run i.world i.frame = none →
      P.Waits asked me i.world i.frame (.idle s)) ∧
    ∀ a, LocalCreate.run i.world i.frame = some a →
      ∃ t, P.Answers asked me i.world i.frame a s t ∧ Explains P asked me rest t

namespace Package
variable (P : Package) (init : Bytes)

/-- What the creation transaction carries. Nothing is assumed about the bytes behind the creation code. -/
def initcode (_ : Package) (init : Bytes) (o : Order) : Bytes := init ++ o.data

/-- What a creation may do. There is no other way to fail than those listed.
    In particular too little gas is the only excuse for `exhausted`, see `Begins.decided`.
    A creation that succeeds or reverts has used at most `need` after the price of the transaction (`paid`). -/
inductive Begins [Hash] (asked : List Bytes) (need : Nat) (o : Order) : Birth → Prop
  /-- The gas does not pay for the transaction itself. -/
  | invalid (low : o.gas < o.intrinsic (P.initcode init o)) :
      Begins asked need o .invalid
  /-- No transaction can create a contract with more bytes than this. -/
  | long (big : 49152 < (P.initcode init o).length) : Begins asked need o .invalid
  | short (low : o.gas < o.intrinsic (P.initcode init o) + need) : Begins asked need o .exhausted
  /-- A constructor cannot fail with `invalid`, such a package gets no certificate. -/
  | failed (why : Spec.Failure) (real : why ≠ .invalid)
      (flow : (Abi.create P.spec (ctx (o.entry (P.initcode init o)) (o.frame (P.initcode init o)))
        o.data).Permits [] (.failure why))
      (paid : o.gas ≤ o.left (P.initcode init o) + (o.intrinsic (P.initcode init o) + need)) :
      Begins asked need o (.failed (Abi.failure P.spec why))
  | done (j : State) (r : Spec.Outcome)
      (flow : (Abi.create P.spec (ctx (o.entry (P.initcode init o)) (o.frame (P.initcode init o)))
        o.data).Permits [] (.success r))
      (logs : j.ledger.state.logs = o.world.ledger.state.logs ++ r.logs.map (Abi.log P.spec o.me.val))
      (ready : P.At asked (account o.me j) (.idle r.state))
      /- The new contract got what was paid for it, and nothing else in the world has changed. -/
      (world : Newborn o.world j o.sender o.me o.value)
      (paid : o.gas ≤ o.left (P.initcode init o) + (o.intrinsic (P.initcode init o) + need)) :
      Begins asked need o (.created j)

/-- The standard encoding of accepted arguments is decoded to these arguments. -/
def Usual : Prop := ∀ (c : Spec.Ctx) {args : List Nat}, Spec.accepts P.spec.creation.inputs args = true →
  Abi.create P.spec c (Abi.encode P.spec.creation.inputs args) = P.spec.create c args

/-- The certificate of the initcode. `need` is the gas that always suffices
    after the intrinsic price, the deposit of the code included. -/
structure Constructor (need : Nat) : Prop where
  usual : P.Usual
  /-- The machine takes no code that begins with 0xef. -/
  counts : P.spec.owes ≠ none → P.CountsEther
  creates : ∀ [H : Hash] {asked : List Bytes} {o : Order},
    o.Lawful → P.Ticks (blockTime o.world) →
    (∀ b ∈ (birthGame o (P.initcode init o)).asked H, b ∈ asked) →
    ¬ Collides H P.layout.risk asked →
    ∃ b, birth o (P.initcode init o) = some b ∧ P.Begins init asked need o b

/-- The most a creation transaction without access list pays before the
    initcode runs. No byte costs more than 16. Strings are as long as they can be. -/
def creationPrice : Nat :=
  let n := init.length + Abi.size P.spec.creation.inputs
  21000 + 32000 + 2 * EVM.words n + 16 * n

/-- The same for a call of a method with exactly its arguments, in the form that `Abi.encode` gives them. -/
def callPrice (m : Spec.Method) : Nat := 21000 + 16 * (4 + Abi.size m.inputs)

/-- The least that a transaction with `n` bytes of data pays since Prague (EIP-7623), whatever it executes. No byte costs more than 40. -/
def floorPrice (n : Nat) : Nat := 21000 + 40 * n

/-- No chain has larger blocks. This keeps `Package.block` from being set to
    a number that makes every bound pass. -/
def ceiling : Nat := 2^32

/-- So code that the executor refuses as too expensive could not run in any block. -/
example : ceiling = Exec.dearest := rfl

/-- Every operation fits a block. Without this a contract could be certified
    that nobody can ever use. The first prices are those of Cancun, and `data`
    is the other one that a transaction can have to pay since Prague.
    The package can name methods in `unbounded` whose bound does not fit. They need a call that succeeds instead, see `Package.Usable`. -/
structure Affordable (need : Nat) : Prop where
  block : P.block ≤ ceiling
  creation : P.creationPrice init + need ≤ P.block
  methods : ∀ m ∈ P.spec.methods, callPrice m + (P.gas.lookup m.canonical).getD 0 ≤ P.block ∨ m.canonical ∈ P.unbounded
  idle : 21000 + P.idle ≤ P.block
  bare : 21000 + P.bare ≤ P.block
  data : floorPrice (init.length + Abi.size P.spec.creation.inputs) ≤ P.block ∧
    ∀ m ∈ P.spec.methods, floorPrice (4 + Abi.size m.inputs) ≤ P.block

instance (need : Nat) : Decidable (P.Affordable init need) :=
  decidable_of_iff (P.block ≤ ceiling ∧ P.creationPrice init + need ≤ P.block ∧
    (∀ m ∈ P.spec.methods, callPrice m + (P.gas.lookup m.canonical).getD 0 ≤ P.block ∨ m.canonical ∈ P.unbounded) ∧
    21000 + P.idle ≤ P.block ∧ 21000 + P.bare ≤ P.block ∧ floorPrice (init.length + Abi.size P.spec.creation.inputs) ≤ P.block ∧
    ∀ m ∈ P.spec.methods, floorPrice (4 + Abi.size m.inputs) ≤ P.block)
    ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩⟩

/-- Everything that is computed for one package. -/
structure Certificate (need : Nat) : Prop where
  runtime : P.Frames
  creation : P.Constructor init need
  affordable : P.Affordable init need
  /-- The ABI model covers every type in use, and no two methods share a
      selector. Otherwise the second one could never be called. -/
  wire : Abi.static P.spec = true
  code : P.runtime ≠ []

/-- With enough gas the specification alone decides how a creation ends. In
    the case `call` every answer of the other contract leads to the failure. A
    constructor that needs an answer to succeed is not certified yet. -/
def Settles [Hash] (asked : List Bytes) (o : Order) (b : Birth) : Prop :=
  let c := P.initcode init o
  match Abi.create P.spec (ctx (o.entry c) (o.frame c)) o.data with
  | .done r => ∃ j, b = .created j ∧ P.At asked (account o.me j) (.idle r.state) ∧
      j.ledger.state.logs = o.world.ledger.state.logs ++ r.logs.map (Abi.log P.spec o.me.val)
  | .fail why => b = .failed (Abi.failure P.spec why)
  | .call q w k => ∃ why, (Spec.Flow.call q w k).Fails why ∧ b = .failed (Abi.failure P.spec why)
  | .stuck => False

/-- A creation in any world and any lawful history after it follow the
    specification. `asked` contains everything the chain hashes on the way.
    Block times matter only to a package that declares `clock`. -/
def Conforms [H : Hash] (need : Nat) (o : Order) (txs : List Transaction) : Prop :=
  o.Lawful → P.Ticks (blockTime o.world) →
    ∃ asked b, birth o (P.initcode init o) = some b ∧ ¬ Collides H P.layout.risk asked ∧
      P.Begins init asked need o b ∧
      ((P.initcode init o).length ≤ 49152 → o.intrinsic (P.initcode init o) + need ≤ o.gas → P.Settles init asked o b) ∧
      ∀ j, b = .created j → Core.Lawful P.CountsEther o.me txs j → P.Timed txs →
        (∀ p ∈ hashedRuns Transaction.turn txs j, p ∈ asked) ∧
        ∀ s, P.At asked (account o.me j) (.idle s) → P.Explains asked o.me txs s

end Package

/-! ### Proof -/

variable {P : Package} {me : Address}

section
variable [H : Hash] {asked : List Bytes}

omit H in
/-- A contract without external calls. -/
theorem Package.Runtime.frames (cert : P.Runtime) (free : P.guard = none) : P.Frames := by
  have owes := cert.owes
  have still (x : Account) : P.lock x = 0 := by unfold Package.lock; rw [free]
  have enter {H : Hash} {asked : List Bytes} {me : Address} {j : State} {f : Frame} {φ : Phase}
      (e : P.Entry asked me j f φ) : ∃ s, φ = .idle s ∧ ∃ o t, run j f = some o ∧
        P.Meets asked j f s o t ∧ P.Ready asked me o.pending t := by
    have rest := e.at_.phase
    match φ, rest with
    | .idle s, ⟨_,stands,valid⟩ =>
      exact ⟨s,rfl,cert.call ⟨e.at_.code,e.at_.fixed _ rfl,stands,valid,e.at_.keyed _ rfl,e.at_.words,e.at_.brief,e.at_.quiet,e.tick⟩
        ⟨e.own.1,e.own.2,e.native,e.sane.small,e.sane.value,e.sane.data⟩ e.funds e.sane.ether
        (fun b m => e.known b (hashed_within b m (by rw [e.own.2]; exact e.native))) e.safe⟩
    | .busy none, ⟨off,_⟩ => exact absurd (still _) off
    | .busy (some _), ⟨off,_⟩ => exact absurd (still _) off
  have quiet {H : Hash} {asked : List Bytes} {j : State} {f : Frame} {s t : Spec.State} {o : Outcome}
      (h : P.Meets asked j f s o t) : o.observed = [] := by
    cases h with
    | short _ out => rw [out]
    | static _ _ out => rw [out]
    | failed _ _ _ _ seen _ => exact seen
    | done _ _ _ _ _ _ seen _ => exact seen
  have none_ {H : Hash} {asked : List Bytes} {j : State} {f : Frame} {s t : Spec.State} {o : Outcome}
      (h : P.Meets asked j f s o t) (ran : run j f = some o) :
      ∀ v ∈ talks (f.gas+1) (start j f), v.Idle :=
    talks_quiet (Nat.lt_succ_self _) (run_eval ran) (quiet h)
  refine .of_run ?_ ?_ ?_
  · intro H asked me j f φ a e ran
    obtain ⟨s,rfl,o,t,done,meets,ready⟩ := enter e
    rw [ran] at done
    cases done
    refine ⟨.idle t,?_,⟨ready.code,fun _ e => by cases e; exact ready.fixed,ready.words,ready.brief,ready.quiet,fun _ e => by cases e; exact ready.keyed,⟨still _,ready.stands,ready.valid⟩,fun _ _ => .free owes _ _⟩⟩
    have idle := none_ meets ran
    cases meets with
    | short low out => exact .short (Nat.lt_of_lt_of_le low (Nat.le_add_right _ _)) (by rw [out]) (by rw [out])
    | static ro writes out => exact .static ro writes (by rw [out]) (by rw [out])
    | failed why flow exit back seen paid =>
      obtain ⟨_,g,eq,fails⟩ := flow
      rw [List.take_nil,Exec.after_nil] at eq
      cases eq
      exact .failed why 0 _ (.nil _) (.inl fails) exit back fun real => Nat.le_trans (paid real) (Nat.le_add_right _ _)
    | done r flow exit logs stands kept seen paid =>
      obtain ⟨g,eq,flow⟩ := flow
      rw [Exec.after_nil] at eq
      cases eq
      have idle := fun v (m : v ∈ P.foreign _) => idle v (Package.foreign_mem m)
      refine .done r ?_ exit ?_ kept.transient (congrFun kept.code _) (Nat.le_trans paid (Nat.le_add_right _ _))
      · have := Package.Walk.skips (P := P) (asked := asked) (me := f.owner) (now := blockTime j)
          (φ := .idle s) (P.flow (ctx j f) (Abi.input P.spec f.data) (.idle s)) _ idle
        change P.Walk asked f.owner _ (.idle s) _ _ (P.spec.enter s _ _) at this
        rwa [flow] at this
      · have alone : Alone f.owner j a.pending _ :=
          ⟨kept.code,kept.balance,kept.nonce,kept.time,kept.others,logs⟩
        generalize P.foreign (talks (f.gas+1) (start j f)) = vs at idle
        induction vs with
        | nil => exact .last alone
        | cons v vs ih =>
          exact .skip (idle v List.mem_cons_self) (ih fun u m => idle u (List.mem_cons_of_mem _ m))
  · intro H asked me j f φ a e ran
    obtain ⟨s,rfl,o,t,done,meets,_⟩ := enter e
    rw [ran] at done
    cases done
    have idle := none_ meets ran
    constructor
    · generalize talks (f.gas+1) (start j f) = vs at idle
      generalize f.gas = gas
      induction vs generalizing gas with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨by rcases idle v List.mem_cons_self with r | ⟨_,_,r⟩ <;> rw [r] <;> trivial,
          ih (fun u m => idle u (List.mem_cons_of_mem _ m)) _⟩
    · intro v m t b eq
      rcases idle v m with r | ⟨_,_,r⟩ <;> rw [r] at eq <;> cases eq
  · intro H asked me j f φ e stop
    obtain ⟨_,_,o,_,done,_⟩ := enter e
    rw [stop] at done
    cases done

theorem Package.Frames.rely (cert : P.Frames) (native : World.Calls.precompile me = false)
    (safe : ¬ Collides H P.layout.risk asked) (gas : Nat) :
    Rely me asked (P.rules asked me) gas := fun _ routed sane inv known ran =>
  have kept := (cert.disciplined native safe).call routed sane inv known ran
  ⟨kept.inv,kept.rel⟩

/-- One transaction to any contract. -/
theorem Package.Frames.answer (cert : P.Frames) (native : World.Calls.precompile me = false)
    (solid : P.runtime ≠ []) (safe : ¬ Collides H P.layout.risk asked) {j : State} {f : Frame}
    {a : Outcome} {s : Spec.State} (sane : Sane j f) (routed : Routed me j f) (tick : P.Ticks (blockTime j))
    (ready : P.At asked (prior me j f) (.idle s))
    (known : ∀ b ∈ (factoryGame j f).asked H, b ∈ asked) (ran : LocalCreate.run j f = some a) :
    ∃ t, P.Answers asked me j f a s t := by
  have D := cert.disciplined native safe
  have runs : World.Calls.precompile f.codeAt = false ∧
      LocalCreate.drive j (f.gas+1) (start j f) = some a := by
    unfold LocalCreate.run at ran
    split at ran
    · contradiction
    · exact ⟨Bool.eq_false_iff.mpr (by assumption),ran⟩
  have asks : ∀ b ∈ (followCreate j (f.gas+1) (start j f)).asked H, b ∈ asked := fun b m =>
    known b (by rw [factoryGame,ite_eq_right (by simp [runs.1])]; exact m)
  have facts := talks_known sane.start asks
  have below (h : ∀ v ∈ talks (f.gas+1) (start j f), ∀ t b, v.result = .called t b →
      Routed me t.entry t.child ∧ (P.rules asked me).Inv (prior me t.entry t.child)) :
      ∀ v ∈ talks (f.gas+1) (start j f), ∀ t b, v.result = .called t b →
        P.Observed asked me t.entry t.child b := fun v m t b e =>
    have ⟨sane,ran,known⟩ := facts v m t b e
    have ⟨routed,inv⟩ := h v m t b e
    have kept := D.call routed sane inv known ran
    ⟨kept.meets,kept.nested⟩
  by_cases own : f.owner = me
  · have entry : P.Entry asked me j f (.idle s) :=
      ⟨⟨own,(routed own).1⟩,(routed own).2,native,sane,tick,ready,known,safe,cert.rely native safe _⟩
    obtain ⟨ψ,acts,after⟩ := cert.acts entry ran
    have later := (acts.later own (routed own).2 sane (prior_covered own ready)).1
    cases later with
    | idle moves =>
      refine ⟨_,fun _ => acts,below fun v m t b e => ?_,fun h => absurd own h,moves,after⟩
      have ⟨routed,phase⟩ := (cert.calls entry ran).2 v m t b e
      exact ⟨routed,by rw [show (prior me t.entry t.child).time = _ from (talks_time v m).2 t b e]; exact tick,phase⟩
  · rw [prior_foreign own] at ready
    have ⟨head,rest⟩ := top_walk D (fun _ ⟨_,_,h⟩ => h.code.solid solid) sane.start own
      ⟨tick,_,ready⟩ ⟨tick,_,ready⟩ (D.refl _) asks
    obtain ⟨ψ,after,later,_⟩ := (rest a runs.2).2.2.2.2 _ ready
    cases later with
    | idle moves =>
      refine ⟨_,fun h => absurd h.1 own,below fun v m t b e => ?_,fun _ v m t b e => ?_,moves,after⟩
      · have ⟨routed,inv,_⟩ := head v m t b e
        exact ⟨routed,inv⟩
      · obtain ⟨χ,at_,later,_⟩ := (head v m t b e).2.2.2.2.2 _ ready
        cases later with
        | idle moves => exact ⟨_,moves,at_⟩

theorem Package.Frames.explains (cert : P.Frames) (native : World.Calls.precompile me = false)
    (solid : P.runtime ≠ []) (counts : P.spec.owes ≠ none → P.CountsEther) (safe : ¬ Collides H P.layout.risk asked) (txs : List Transaction) {j : State}
    {s : Spec.State} (ready : P.At asked (account me j) (.idle s)) (lawful : Lawful P.CountsEther me txs j) (timed : P.Timed txs)
    (known : ∀ b ∈ hashedRuns Transaction.turn txs j, b ∈ asked) : P.Explains asked me txs s := by
  induction txs generalizing j s with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨link,later⟩ := lawful
    have here : P.At asked (prior me i.world i.frame) (.idle s) :=
      ready.later link.code link.storage link.transient fun owes => link.ether (counts owes)
    rw [hashedRuns] at known
    have mine : ∀ b ∈ (factoryGame i.world i.frame).asked H, b ∈ asked := fun b m =>
      known b (List.mem_append_left _ m)
    have tick := timed i List.mem_cons_self
    refine ⟨fun own stop => ?_,fun a ran => ?_⟩
    · exact cert.total ⟨own,(link.routed own.1).2,native,link.sane,tick,here,mine,safe,cert.rely native safe _⟩ stop
    · obtain ⟨t,answers⟩ := cert.answer native solid safe link.sane link.routed tick here mine ran
      refine ⟨t,answers,ih answers.ready (later a ran)
        (fun k m => timed k (List.mem_cons_of_mem _ m)) fun b m => known b (List.mem_append_right _ ?_)⟩
      rw [Transaction.turn,factoryGame_eval,ran]; exact m

omit H in
theorem Package.Begins.decided [H : Hash] {init : Bytes} {need : Nat} {o : Order} {b : Birth}
    (h : P.Begins init asked need o b) (fits : (P.initcode init o).length ≤ 49152) (enough : o.intrinsic (P.initcode init o) + need ≤ o.gas) :
    P.Settles init asked o b := by
  unfold Package.Settles
  cases h with
  | invalid low => omega
  | long big => omega
  | short low => omega
  | failed why _ flow =>
    obtain ⟨n,g,e,fails⟩ := flow
    rw [List.take_nil,Exec.after_nil] at e
    cases e
    dsimp only
    split
    next eq => rw [eq] at fails; cases fails
    next eq => rw [eq] at fails; cases fails; rfl
    next eq => rw [eq] at fails; exact ⟨why,fails,rfl⟩
    next eq => rw [eq] at fails; cases fails
  | done j r flow logs ready _ =>
    obtain ⟨g,e,done⟩ := flow
    rw [Exec.after_nil] at e
    cases e
    dsimp only
    rw [done]
    exact ⟨j,rfl,ready,logs⟩

/-- A contract exists only if the bytes behind the creation code encode arguments of the right types, and it got these. -/
theorem Package.Begins.decodes [H : Hash] {init : Bytes} {need : Nat} {o : Order} {j : State}
    (h : P.Begins init asked need o (.created j)) : ∃ args r, Abi.Decodes P.spec o.data args ∧
      (P.spec.create (ctx (o.entry (P.initcode init o)) (o.frame (P.initcode init o))) args).Permits [] (.success r) ∧
      P.At asked (account o.me j) (.idle r.state) := by
  cases h with
  | done j r flow _ ready _ =>
    obtain ⟨args,good,flow⟩ := Abi.create_done flow
    exact ⟨args,r,good,flow,ready⟩

/-- Without a collision there is no exception, whatever the hash is. -/
theorem Package.Certificate.conforms {init : Bytes} {need : Nat} (cert : P.Certificate init need)
    (o : Order) (txs : List Transaction)
    (made : ∀ b ∈ (birthGame o (P.initcode init o)).asked H, b ∈ asked)
    (called : ∀ j, birth o (P.initcode init o) = some (.created j) →
      ∀ b ∈ hashedRuns Transaction.turn txs j, b ∈ asked)
    (safe : ¬ Collides H P.layout.risk asked) : P.Conforms init need o txs := by
  intro ok tick
  obtain ⟨b,done,begins⟩ := cert.creation.creates ok tick made safe
  refine ⟨asked,b,done,safe,begins,begins.decided,fun j e lawful timed => ?_⟩
  subst e
  exact ⟨called j done,fun s ready => cert.runtime.explains ok.native cert.code cert.creation.counts safe txs ready lawful timed (called j done)⟩

end

/-! ### Gas -/

/-- The bound of every input fits a block, except for the methods that the package names as `unbounded`. -/
theorem Package.Affordable.claim {init : Bytes} {need : Nat} (h : P.Affordable init need)
    (data : Bytes) (bounded : ∀ m, Abi.target P.spec data = some m → m.canonical ∉ P.unbounded) : 21000 + P.claim data ≤ P.block := by
  unfold Package.claim
  unfold Abi.target at bounded ⊢
  split
  next m eq =>
    have fits := bounded m eq
    split at eq
    · contradiction
    · have := (h.methods m (List.mem_of_find?_eq_some eq)).resolve_right fits
      unfold Package.callPrice at this
      omega
  next =>
    split
    · exact h.bare
    · exact h.idle

theorem base_le (c : Bytes) :
    EVM.Deployment.base c ≤ 21000 + 32000 + 2 * EVM.words c.length + 16 * c.length := by
  have each : ∀ (n : Nat), c.foldl (fun acc b => acc + if b = 0 then 4 else 16) n ≤
      n + 16 * c.length := by
    induction c with
    | nil => intro n; exact Nat.le_refl _
    | cons b c ih =>
      intro n
      refine Nat.le_trans (ih _) ?_
      rw [List.length_cons]
      dsimp only
      split <;> omega
  have := each 0
  unfold EVM.Deployment.base
  omega

/-- The gas of a block always pays for a creation with accepted arguments. -/
theorem Package.Affordable.enough {init : Bytes} {need : Nat} (h : P.Affordable init need)
    {o : Order} {args : List Nat} (wire : P.spec.creation.inputs.all Abi.Slot.taken = true)
    (accepts : Spec.accepts P.spec.creation.inputs args = true) (usual : o.data = Abi.encode P.spec.creation.inputs args)
    (plain : o.access = []) (gas : P.block ≤ o.gas) : o.intrinsic (P.initcode init o) + need ≤ o.gas := by
  have price := base_le (P.initcode init o)
  have fits := h.creation
  have long : (P.initcode init o).length ≤ init.length + Abi.size P.spec.creation.inputs := by
    unfold Spec.accepts at accepts
    have length := accepts
    rw [Bool.and_eq_true,beq_iff_eq] at length
    rw [Package.initcode,List.length_append,usual,Abi.encode_length length.1]
    exact Nat.add_le_add_left (Abi.extent_le wire accepts) _
  unfold Order.intrinsic
  rw [plain]
  change EVM.Deployment.base _ + 0 + need ≤ _
  unfold Package.creationPrice at fits
  dsimp only at fits
  have : EVM.words (P.initcode init o).length ≤ EVM.words (init.length + Abi.size P.spec.creation.inputs) := by
    unfold EVM.words; omega
  omega

/-! ### The adversary -/

/-- It hashes before the creation and between transactions, sees everything
    and chooses every step from what it saw. -/
structure Adversary where
  order : Game Order
  player : Order → Option Birth → Player Transaction
  /-- The most transactions it sends. -/
  rounds : Nat

namespace Adversary
variable (A : Adversary) (P : Package) (init : Bytes)

def launch : Game (Order × Option Birth) :=
  A.order.bind fun o => (birthGame o (P.initcode init o)).bind fun r => .done (o,r)

/-- The world after the creation. -/
def after (b : Order × Option Birth) : State :=
  match b.2 with
  | some (.created j) => j
  | _ => b.1.world

def game : Game (List Transaction × Option (List Outcome × State)) :=
  (A.launch P init).bind fun b => play Transaction.turn (A.player b.1 b.2) A.rounds [] (after b)

/-- The hashes it computed itself. -/
def offline (H : Hash) : Nat :=
  let b := (A.launch P init).eval H
  (A.order.asked H).length +
    Storage.offline (H := H) Transaction.turn (A.player b.1 b.2) A.rounds [] (after b)

/-- The gas limits of the creation and of all transactions it sent. -/
def gas (H : Hash) : Nat :=
  ((A.launch P init).eval H).1.gas + (((A.game P init).eval H).1.map Transaction.limit).sum

theorem launch_eval (H : Hash) : (A.launch P init).eval H = (A.order.eval H,
    birth (H := H) (A.order.eval H) (P.initcode init (A.order.eval H))) := by
  simp only [launch,Game.eval_bind,birthGame_eval,Game.eval]

theorem launch_asked (H : Hash) : (A.launch P init).asked H = A.order.asked H ++
    (birthGame (A.order.eval H) (P.initcode init (A.order.eval H))).asked H := by
  simp only [launch,Game.asked_bind,Game.asked,List.append_nil]

/-- Thirty gas buy one hash, so gas limits the hashes made on chain. -/
theorem hashes (H : Hash) :
    ((A.game P init).asked H).length ≤ A.offline P init H + A.gas P init H / 30 := by
  have made := birthGame_count (H := H) (A.order.eval H) (P.initcode init (A.order.eval H))
  have played := play_count (H := H) Transaction.turn Transaction.limit
    (fun i _ => Nat.le_trans (factoryGame_count i.world i.frame) (Nat.add_le_add_left (by decide) _))
    (A.player ((A.launch P init).eval H).1 ((A.launch P init).eval H).2) A.rounds []
    (after ((A.launch P init).eval H))
  unfold offline gas
  rw [game,Game.asked_bind,Game.eval_bind,List.length_append,launch_asked,List.length_append]
  have who : ((A.launch P init).eval H).1 = A.order.eval H := by rw [launch_eval]
  dsimp only at played ⊢
  rw [who] at played ⊢
  omega

/-- A deterministic statement about hashes without a collision fails rarely
    against an adversary. -/
theorem sound (R : Risk) (plain : R.named = []) (Good : Hash → Order → List Transaction → Prop)
    (conforms : ∀ (H : Hash) (asked : List Bytes) (o : Order) (txs : List Transaction),
      (∀ b ∈ (birthGame o (P.initcode init o)).asked H, b ∈ asked) →
      (∀ j, birth (H := H) o (P.initcode init o) = some (.created j) →
        ∀ b ∈ hashedRuns (H := H) Transaction.turn txs j, b ∈ asked) →
      ¬ Collides H R asked → Good H o txs)
    (offline gas : Nat) (less : ∀ H, A.offline P init H ≤ offline) (cheap : ∀ H, A.gas P init H ≤ gas)
    {domain : List Bytes} (nodup : domain.Nodup)
    (cover : ∀ H, ∀ p ∈ (A.game P init).asked H, p ∈ domain) (H : Hash) :
    Pr domain H (fun K => ¬ Good K (A.order.eval K) ((A.game P init).eval K).1) ≤
      ((R.cost (offline + gas/30) : Nat) : Rat) / (2^256 : Nat) := by
  have := launch_sound R plain Transaction.turn (A.launch P init) after
    (fun K b txs _ => Good K b.1 txs)
    (by
      intro K txs safe
      rw [launch_eval] at safe ⊢
      rw [launch_asked] at safe
      refine conforms K _ _ txs
        (fun b m => List.mem_append_left _ (List.mem_append_right _ m)) ?_ safe
      intro j done b m
      refine List.mem_append_right _ ?_
      rw [after]
      simp only [done]
      exact m)
    (fun b => A.player b.1 b.2) A.rounds (offline + gas/30)
    (fun K => Nat.le_trans (A.hashes P init K)
      (Nat.add_le_add (less K) (Nat.div_le_div_right (cheap K)))) nodup cover H
  simpa only [game,Game.eval_bind,launch_eval] using this

end Adversary

/-- The meaning of a certificate. Nothing here depends on how it was found. -/
structure Package.Guarantee (P : Package) (init : Bytes) (need : Nat) : Prop where
  /-- Every bound of the statement fits a block. -/
  affordable : P.Affordable init need
  /-- No two methods share a selector. -/
  wire : Abi.static P.spec = true
  usual : P.Usual
  /-- For every hash function, a creation and a history in which no two
      hashed inputs collide follow the specification. -/
  exact : ∀ [H : Hash] (asked : List Bytes) (o : Order) (txs : List Transaction),
    (∀ b ∈ (birthGame o (P.initcode init o)).asked H, b ∈ asked) →
    (∀ j, birth o (P.initcode init o) = some (.created j) →
      ∀ b ∈ hashedRuns Transaction.turn txs j, b ∈ asked) →
    ¬ Collides H P.layout.risk asked → P.Conforms init need o txs
  /-- For a random hash, an adversary that computes at most `offline` hashes
      and pays for at most `gas` gas almost never sees anything else. -/
  likely : ∀ (A : Adversary) (offline gas : Nat),
    (∀ H, A.offline P init H ≤ offline) → (∀ H, A.gas P init H ≤ gas) → P.layout.named = [] →
    ∀ {domain : List Bytes}, domain.Nodup → (∀ H, ∀ p ∈ (A.game P init).asked H, p ∈ domain) →
    ∀ H, Pr domain H (fun K =>
        ¬ P.Conforms (H := K) init need (A.order.eval K) ((A.game P init).eval K).1) ≤
      ((P.layout.risk.cost (offline + gas/30) : Nat) : Rat) /
        (2^256 : Nat)

/-- The one theorem behind every certificate. -/
theorem Package.Certificate.guarantee {init : Bytes} {need : Nat} (cert : P.Certificate init need) :
    P.Guarantee init need where
  affordable := cert.affordable
  wire := cert.wire
  usual := cert.creation.usual
  exact _ o txs made called safe := cert.conforms o txs made called safe
  likely A offline gas less cheap plain _ nodup cover H :=
    A.sound P init P.layout.risk plain (fun K o txs => P.Conforms (H := K) init need o txs)
      (fun K _ o txs made called safe => cert.conforms (H := K) o txs made called safe)
      offline gas less cheap nodup cover H

end Hence.Core
