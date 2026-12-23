import Hence.Core.Sound.Isolation
import Hence.Core.Exec.Package
import Hence.Core.Storage.Gas

/-! The theorem a certified package gives, whatever the package is.

`Package.Runtime` speaks about one entry into the code. Here it is extended to
the creation and to any history of transactions in a world full of hostile
contracts, for every hash without a collision and with the probability that an
adversary finds one. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Execution Storage Sound

/-! ### What is guaranteed -/

/-- What a contract can learn about a call into it. -/
structure Genuine (me : Address) (c : Spec.Ctx) : Prop where
  self : c.self = me.val
  sender : c.sender < 2^160
  value : c.value < modulus
  balance : c.balance < modulus
  time : c.time < modulus

/-- Finitely many successful entries of the specification. -/
inductive Package.Moves (P : Package) (me : Address) : Spec.State → Spec.State → Prop
  | refl (s : Spec.State) : Moves P me s s
  | step {s t : Spec.State} {r : Spec.Outcome} (c : Spec.Ctx) (i : Spec.Input) (real : Genuine me c)
      (flow : (P.spec.enter s c i).Permits [] (.success r)) (rest : Moves P me r.state t) :
      Moves P me s t

/-- One frame of the contract. It starts in a state of the specification and
    does what the specification says in each such state. -/
def Package.Obeys (P : Package) [Hash] (asked : List Bytes) (me : Address) : Inspection :=
  fun j f a => (∃ s, P.Ready asked me j s) ∧
    ∀ s, P.Ready asked me j s → ∃ t, P.Meets asked j f s a t ∧ P.Ready asked me a.pending t

/-- A transaction to any contract. The adversary supplies the whole world it
    starts in. Only the account of the contract is not free, see `Follows`. -/
structure Transaction where
  world : State
  frame : Frame

def Transaction.turn : Turn Transaction := fun i _ => (i.world,i.frame)

/-- A transaction pays 21000 gas before its frame starts. -/
def Transaction.limit (i : Transaction) : Nat := i.frame.gas + 21000

/-- The transaction starts where `j` left the contract. Its transient storage
    may have been cleared. Nothing is said about balances or other accounts. -/
structure Transaction.Follows (me : Address) (i : Transaction) (j : State) : Prop where
  code : i.world.ledger.code me = j.ledger.code me
  storage : i.world.ledger.state.current me = j.ledger.state.current me
  transient : i.world.ledger.state.transient me = j.ledger.state.transient me ∨
    i.world.ledger.state.transient me = fun _ => 0
  /-- Less than `2^256` wei exist, and the gas and the input are machine words. -/
  sane : Sane i.world i.frame
  /-- A transaction executes the code of the account it is sent to. -/
  routed : Routed me i.frame

def Lawful [Hash] (me : Address) : List Transaction → State → Prop
  | [], _ => True
  | i :: rest, j => i.Follows me j ∧ ∀ a, run i.world i.frame = some a → Lawful me rest a.pending

/-- What one transaction did to a contract in the state `s`. -/
structure Package.Answers (P : Package) [Hash] (asked : List Bytes) (me : Address) (j : State)
    (f : Frame) (a : Outcome) (s t : Spec.State) : Prop where
  /-- A transaction sent to the contract itself returns what is specified. -/
  direct : Own me f → P.Meets asked j f s a t
  /-- So does every call to it from other contracts, at any depth. This
      includes calls that a reverting caller undoes later. -/
  nested : Watched (fun k g b => Own me g → P.Obeys asked me k g b) j (start j f) a
  /-- The state changed by entries of the specification and nothing else. -/
  moves : P.Moves me s t
  ready : P.Ready asked me a.pending t

/-- A history. The contract itself always finishes. Execution stops only when
    another contract leaves the supported machine. -/
def Package.Explains (P : Package) [Hash] (asked : List Bytes) (me : Address) :
    List Transaction → Spec.State → Prop
  | [], _ => True
  | i :: rest, s => (Own me i.frame → ∃ a, run i.world i.frame = some a) ∧
    ∀ a, run i.world i.frame = some a →
      ∃ t, P.Answers asked me i.world i.frame a s t ∧ Explains P asked me rest t

/-- What the deployer chooses. -/
structure Order where
  request : Creation.Request
  args : List Nat

namespace Package
variable (P : Package) (init : Bytes)

/-- The creation transaction carries the encoded constructor arguments. -/
def initcode (o : Order) : Bytes := init ++ Abi.encode P.spec.creation.inputs o.args

/-- The account a successful creation leaves behind. -/
def newborn (me : Address) (code : Bytes) (post : EVM.Storage.State) : State :=
  {ledger := {
    state := {current := fun a => if a = me then post.current else fun _ => 0}
    code := fun a => if a = me then code else []}}

/-- The state a specification prescribes for a new contract. The constructor
    must not depend on the balance, which the creation model does not supply. -/
structure Born (o : Order) (logs : List EVM.Storage.Log) (s : Spec.State) : Prop where
  flow : ∀ balance, ∃ r, (P.spec.create ⟨o.request.sender.val,o.request.addr.val,o.request.value,
    balance,o.request.now.val⟩ o.args).Permits [] (.success r) ∧ r.state = s ∧
    logs = r.logs.map (Abi.log P.spec o.request.addr.val)

/-- Requests the network and the ABI allow. -/
structure Order.Lawful (o : Order) : Prop where
  native : World.Calls.precompile o.request.addr = false
  value : o.request.value < modulus
  gas : o.request.gas < modulus
  args : Spec.accepts P.spec.creation.inputs o.args = true

/-- The certificate of the initcode. -/
structure Constructor : Prop where
  creates : ∀ [H : Hash] {asked : List Bytes} {o : Order} {code : Bytes}
    {post : EVM.Storage.State} {used : Nat}, Order.Lawful P o →
    (∀ b ∈ (createGame (P.initcode init o) o.request).asked H, b ∈ asked) →
    ¬ Collides H P.layout.fieldBits asked →
    Creation.run (P.initcode init o) o.request = .created code post used →
    ∃ s, P.Born o post.logs s ∧ P.Ready asked o.request.addr (newborn o.request.addr code post) s

/-- Everything that is computed for one package. -/
structure Certificate : Prop where
  runtime : P.Runtime
  creation : P.Constructor init

/-- A creation and any lawful history after it follow the specification.
    `asked` has to contain everything the chain hashes on the way. -/
def Conforms [H : Hash] (o : Order) (receipt : EVM.Deployment.Receipt) (txs : List Transaction) : Prop :=
  match receipt with
  | .created code post _ =>
    let me := o.request.addr
    Order.Lawful P o → Core.Lawful me txs (newborn me code post) →
      ∃ asked s, ¬ Collides H P.layout.fieldBits asked ∧
        (∀ b ∈ hashedRuns Transaction.turn txs (newborn me code post), b ∈ asked) ∧
        P.Born o post.logs s ∧ P.Ready asked me (newborn me code post) s ∧ P.Explains asked me txs s
  | _ => True

end Package

/-! ### Proof -/

variable {P : Package} {me : Address}

section
variable [H : Hash] {asked : List Bytes}

/-- `Package.Ready` depends on nothing but the account. -/
structure Package.Holds (P : Package) (asked : List Bytes) (x : Account) (s : Spec.State) : Prop where
  code : x.code = P.runtime
  stands : Represents P.layout asked x.storage (P.cells s)
  valid : Spec.Valid P.spec s
  words : ∀ k, k < modulus → x.storage k < modulus
  brief : ∀ k, k < modulus → x.transient k < modulus

theorem Package.holds {j : State} {s : Spec.State} :
    P.Holds asked (account me j) s ↔ P.Ready asked me j s :=
  ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

def Package.rules (P : Package) (asked : List Bytes) (me : Address) : Rules where
  Inv x := ∃ s, P.Holds asked x s
  Rel x y := ∀ s, P.Holds asked x s → ∃ t, P.Holds asked y t ∧ P.Moves me s t
  Meets := P.Obeys asked me

omit H in
theorem Package.Moves.trans {s t u : Spec.State} (a : P.Moves me s t) (b : P.Moves me t u) :
    P.Moves me s u := by
  induction a with
  | refl => exact b
  | step c i real flow _ ih => exact .step c i real flow (ih b)

theorem Package.Meets.moves {j : State} {f : Frame} {a : Outcome} {s t : Spec.State}
    (own : f.owner = me) (sane : Sane j f) (h : P.Meets asked j f s a t) : P.Moves me s t := by
  cases h with
  | short | static | failed => exact .refl _
  | done r flow =>
    exact .step _ _ ⟨by rw [←own]; rfl,f.sender.isLt,sane.value,
      Nat.lt_of_le_of_lt (le_supply _ _) sane.ether,j.ledger.state.timestamp.isLt⟩ flow (.refl _)

omit H in
theorem Package.Meets.quiet [H : Hash] {j : State} {f : Frame} {a : Outcome} {s t : Spec.State}
    (h : P.Meets asked j f s a t) : a.observed = [] := by
  cases h with
  | short _ out => rw [out]
  | static _ _ out => rw [out]
  | failed _ _ _ _ seen => exact seen
  | done _ _ _ _ _ _ seen => exact seen

theorem Package.Runtime.disciplined (cert : P.Runtime) (native : World.Calls.precompile me = false)
    (safe : ¬ Collides H P.layout.fieldBits asked) : Disciplined me asked (P.rules asked me) where
  refl _ s h := ⟨s,h,.refl s⟩
  trans := fun one two s h => by
    obtain ⟨t,ht,st⟩ := one s h
    obtain ⟨u,hu,tu⟩ := two t ht
    exact ⟨u,hu,st.trans tu⟩
  credit := fun _ ⟨s,h⟩ =>
    ⟨⟨s,⟨h.code,h.stands,h.valid,h.words,h.brief⟩⟩,
     fun t k => ⟨t,⟨k.code,k.stands,k.valid,k.words,k.brief⟩,.refl t⟩⟩
  frame := by
    intro j f a own sane inv known ran _
    have each : ∀ s, P.Ready asked me j s →
        ∃ t, P.Meets asked j f s a t ∧ P.Ready asked me a.pending t := by
      intro s ready
      obtain ⟨o,t,done,meets,after⟩ := cert.call ready
        ⟨own.1,own.2,native,sane.gas,sane.value,sane.data⟩ known safe
      rw [ran] at done
      cases done
      exact ⟨t,meets,after⟩
    obtain ⟨s,holds⟩ := inv
    obtain ⟨t,meets,after⟩ := each s (Package.holds.mp holds)
    refine ⟨⟨⟨s,Package.holds.mp holds⟩,each⟩,?_,⟨t,Package.holds.mpr after⟩,?_⟩
    · rw [children_quiet (n := f.gas+1) (Nat.lt_succ_self _) (run_eval ran) meets.quiet]
      exact fun _ m => absurd m List.not_mem_nil
    · intro u hu
      obtain ⟨v,m,r⟩ := each u (Package.holds.mp hu)
      exact ⟨v,Package.holds.mpr r,m.moves own.1 sane⟩

/-- One transaction to any contract. -/
theorem Package.Runtime.answer (cert : P.Runtime) (native : World.Calls.precompile me = false)
    (safe : ¬ Collides H P.layout.fieldBits asked) {j : State} {f : Frame} {a : Outcome}
    {s : Spec.State} (sane : Sane j f) (routed : Routed me f) (ready : P.Ready asked me j s)
    (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (ran : run j f = some a) :
    ∃ t, P.Answers asked me j f a s t := by
  have kept := (cert.disciplined native safe).call routed sane ⟨s,Package.holds.mpr ready⟩ known ran
  by_cases own : f.owner = me
  · obtain ⟨t,meets,after⟩ := (kept.meets ⟨own,routed own⟩).2 s ready
    exact ⟨t,fun _ => meets,kept.nested,meets.moves own sane,after⟩
  · obtain ⟨t,after,moves⟩ := kept.rel s (Package.holds.mpr ready)
    exact ⟨t,fun h => absurd h.1 own,kept.nested,moves,Package.holds.mp after⟩

theorem Package.Runtime.explains (cert : P.Runtime) (native : World.Calls.precompile me = false)
    (safe : ¬ Collides H P.layout.fieldBits asked) (txs : List Transaction) {j : State}
    {s : Spec.State} (ready : P.Ready asked me j s) (lawful : Lawful me txs j)
    (known : ∀ b ∈ hashedRuns Transaction.turn txs j, b ∈ asked) : P.Explains asked me txs s := by
  induction txs generalizing j s with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨link,later⟩ := lawful
    have here : P.Ready asked me i.world s := by
      refine ⟨link.code.trans ready.code,?_,ready.valid,?_,?_⟩
      · change Represents _ _ (i.world.ledger.state.current me) _
        rw [link.storage]; exact ready.stands
      · rw [link.storage]; exact ready.words
      · rcases link.transient with e | e <;> rw [e]
        · exact ready.brief
        · exact fun _ _ => Nat.two_pow_pos 256
    rw [hashedRuns] at known
    have mine : World.Calls.precompile i.frame.codeAt = false →
        ∀ b ∈ hashed i.world (start i.world i.frame), b ∈ asked := fun n b m =>
      known b (List.mem_append_left _ (by
        change b ∈ (runGame i.world i.frame).asked H
        rw [runGame_asked H n]; exact m))
    refine ⟨fun own => ?_,fun a ran => ?_⟩
    · have n : World.Calls.precompile i.frame.codeAt = false := by rw [own.2]; exact native
      obtain ⟨o,_,done,_⟩ := cert.call here
        ⟨own.1,own.2,native,link.sane.gas,link.sane.value,link.sane.data⟩ (mine n) safe
      exact ⟨o,done⟩
    · obtain ⟨t,answers⟩ := cert.answer native safe link.sane link.routed here
        (mine (run_native ran)) ran
      refine ⟨t,answers,ih answers.ready (later a ran) fun b m => known b (List.mem_append_right _ ?_)⟩
      change b ∈ match run i.world i.frame with | none => _ | some a => _
      rw [ran]; exact m

/-- Without a collision there is no exception, whatever the hash is. -/
theorem Package.Certificate.conforms {init : Bytes} (cert : P.Certificate init) (o : Order)
    (txs : List Transaction)
    (created : ∀ b ∈ (createGame (P.initcode init o) o.request).asked H, b ∈ asked)
    (called : ∀ code post used, Creation.run (P.initcode init o) o.request = .created code post used →
      ∀ b ∈ hashedRuns Transaction.turn txs (Package.newborn o.request.addr code post), b ∈ asked)
    (safe : ¬ Collides H P.layout.fieldBits asked) :
    P.Conforms o (Creation.run (P.initcode init o) o.request) txs := by
  unfold Package.Conforms
  split
  next code post used done =>
    intro me ok lawful
    obtain ⟨s,born,ready⟩ := cert.creation.creates ok created safe done
    have known := called code post used done
    exact ⟨asked,s,safe,known,born,ready,cert.runtime.explains ok.native safe txs ready lawful known⟩
  · trivial

end

/-! ### The adversary -/

/-- It hashes before the creation and between transactions, sees everything
    and chooses every step from what it saw. -/
structure Adversary where
  order : Game Order
  player : Order → EVM.Deployment.Receipt → Player Transaction
  /-- The most transactions it sends. -/
  rounds : Nat

namespace Adversary
variable (A : Adversary) (P : Package) (init : Bytes)

def launch : Game (Order × EVM.Deployment.Receipt) :=
  A.order.bind fun o => (createGame (P.initcode init o) o.request).bind fun r => .done (o,r)

/-- The world after the creation. -/
def after (b : Order × EVM.Deployment.Receipt) : State :=
  match b.2 with
  | .created code post _ => Package.newborn b.1.request.addr code post
  | _ => {ledger := {state := {}}}

def game : Game (List Transaction × Option (List Outcome × State)) :=
  (A.launch P init).bind fun b => play Transaction.turn (A.player b.1 b.2) A.rounds [] (after b)

/-- The hashes it computed itself. -/
def offline (H : Hash) : Nat :=
  let b := (A.launch P init).eval H
  (A.order.asked H).length +
    Storage.offline (H := H) Transaction.turn (A.player b.1 b.2) A.rounds [] (after b)

/-- The gas limits of the creation and of all transactions it sent. -/
def gas (H : Hash) : Nat :=
  ((A.launch P init).eval H).1.request.gas + (((A.game P init).eval H).1.map Transaction.limit).sum

theorem launch_eval (H : Hash) : (A.launch P init).eval H = (A.order.eval H,
    Creation.run (H := H) (P.initcode init (A.order.eval H)) (A.order.eval H).request) := by
  simp only [launch,Game.eval_bind,createGame_eval,Game.eval]

theorem launch_asked (H : Hash) : (A.launch P init).asked H = A.order.asked H ++
    (createGame (P.initcode init (A.order.eval H)) (A.order.eval H).request).asked H := by
  simp only [launch,Game.asked_bind,Game.asked,List.append_nil]

/-- Thirty gas buy one hash, so gas limits the hashes made on chain. -/
theorem hashes (H : Hash) :
    ((A.game P init).asked H).length ≤ A.offline P init H + A.gas P init H / 30 := by
  have made := createGame_count (H := H) (P.initcode init (A.order.eval H)) (A.order.eval H).request
  have played := play_count (H := H) Transaction.turn Transaction.limit
    (fun i _ => by change i.frame.gas + 30 ≤ i.frame.gas + 21000; omega)
    (A.player ((A.launch P init).eval H).1 ((A.launch P init).eval H).2) A.rounds []
    (after ((A.launch P init).eval H))
  unfold offline gas
  rw [game,Game.asked_bind,Game.eval_bind,List.length_append,launch_asked,List.length_append]
  have who : ((A.launch P init).eval H).1 = A.order.eval H := by rw [launch_eval]
  dsimp only at played ⊢
  rw [who] at played ⊢
  omega

end Adversary

/-- The meaning of a certificate. Nothing here depends on how it was found. -/
structure Package.Guarantee (P : Package) (init : Bytes) : Prop where
  /-- For every hash function, a creation and a history in which no two
      hashed inputs collide follow the specification. -/
  exact : ∀ [H : Hash] (asked : List Bytes) (o : Order) (txs : List Transaction),
    (∀ b ∈ (createGame (P.initcode init o) o.request).asked H, b ∈ asked) →
    (∀ code post used, Creation.run (P.initcode init o) o.request = .created code post used →
      ∀ b ∈ hashedRuns Transaction.turn txs (newborn o.request.addr code post), b ∈ asked) →
    ¬ Collides H P.layout.fieldBits asked →
    P.Conforms o (Creation.run (P.initcode init o) o.request) txs
  /-- For a random hash, an adversary that computes at most `offline` hashes
      and pays for at most `gas` gas almost never sees anything else. -/
  likely : ∀ (A : Adversary) (offline gas : Nat),
    (∀ H, A.offline P init H ≤ offline) → (∀ H, A.gas P init H ≤ gas) →
    ∀ {domain : List Bytes}, domain.Nodup → (∀ H, ∀ p ∈ (A.game P init).asked H, p ∈ domain) →
    ∀ H, Pr domain H (fun K =>
        let b := (A.launch P init).eval K
        ¬ P.Conforms (H := K) b.1 b.2 ((A.game P init).eval K).1) ≤
      (((offline + gas/30) * (offline + gas/30 - 1) * 2^P.layout.fieldBits : Nat) : Rat) /
        (2^256 : Nat)

/-- The one theorem behind every certificate. -/
theorem Package.Certificate.guarantee {init : Bytes} (cert : P.Certificate init) :
    P.Guarantee init where
  exact _ o txs created called safe := cert.conforms o txs created called safe
  likely A offline gas less cheap domain nodup cover H := by
    have := launch_sound P.layout Transaction.turn (A.launch P init) Adversary.after
      (fun K b txs _ => P.Conforms (H := K) b.1 b.2 txs)
      (by
        intro K txs safe
        rw [Adversary.launch_eval] at safe ⊢
        rw [Adversary.launch_asked] at safe
        refine cert.conforms (H := K) _ txs
          (fun b m => List.mem_append_left _ (List.mem_append_right _ m)) ?_ safe
        intro code post used done b m
        refine List.mem_append_right _ ?_
        rw [Adversary.after]
        simp only [done]
        exact m)
      (fun b => A.player b.1 b.2) A.rounds (offline + gas/30)
      (fun K => Nat.le_trans (A.hashes P init K)
        (Nat.add_le_add (less K) (Nat.div_le_div_right (cheap K)))) nodup cover H
    simpa only [Adversary.game,Game.eval_bind] using this

end Hence.Core
