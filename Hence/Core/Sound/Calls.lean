import Hence.Core.Sound.Isolation
import Hence.Core.Exec.Statement

/-! What a certificate says about a frame that calls other contracts.

The specification is a flow. Its external requests are matched one by one with
the CALL instructions the frame executes. Between them the frame changes its own
storage only, and during them the account is in a phase that tells which
entries are open. A frame without calls is the special case of an empty list. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

/-! ### Requests and replies on the wire -/

namespace Abi

/-- The CALL a request stands for: kind, target and calldata. A view is called
    statically. Creations are not calls. -/
def sent : Spec.Request → Option (Kind × Nat × Bytes)
  | .call target value sig args _ => some (if sig.view then .staticCall else .call value,target,
      EVM.write 4 (EVM.methodID sig.canonical) ++ encode sig.inputs args)
  | .send target value => some (.call value,target,[])
  | .create .. => none

/-- Return data by its output types. An acknowledgement may be empty. -/
def results (outs : List Spec.Slot) (data : Bytes) : Option (List Nat) :=
  if data = [] ∧ outs.map (·.wire) = [.ack] ∧ (Spec.flat outs).length = 1 then some [1]
  else if data.length < 32 * words outs then none
  else some (values (Spec.flat outs)
    ((List.range (words outs)).map fun i => EVM.read 32 (data.drop (32*i))))

/-- What the caller makes of the end of a call. Like in Solidity a method call
    to an address without code has failed, although the machine reports success. -/
def reply (code : Bytes) : Spec.Request → Exit → Spec.Reply
  | .call _ _ sig _ _, .returned data =>
    if code = [] then .failed else ((results sig.outputs data).map .returned).getD .failed
  | .send .., .returned _ => .returned []
  | _, _ => .failed

end Abi

/-- One CALL instruction of a frame and its result. The machine refuses a call
    at the depth limit or without the ether for it. -/
structure Talk where
  parent : Process
  result : Option (Call × Outcome)

namespace Talk

/-- What the instruction asks for, read from the stack and memory. -/
def asks (v : Talk) : Option (Kind × Nat × Bytes) :=
  match parse (((image v.parent)[v.parent.cpu.pc]?).getD 0) v.parent.cpu.stack with
  | .call m => some (m.kind,m.target.val,
      EVM.slice (EVM.slice v.parent.cpu.memory 0 (m.memorySize v.parent.cpu.memory)) m.inOffset m.inSize)
  | _ => none

def reply (v : Talk) (q : Spec.Request) : Spec.Reply :=
  match v.result with
  | none => .failed
  | some (t,b) => Abi.reply (t.entry.ledger.code t.child.codeAt) q b.exit

/-- The world in which the frame goes on. -/
def after (v : Talk) : State :=
  match v.result with
  | none => v.parent.journal
  | some (t,b) => (resume t b).journal

/-- The gas the other contract used up. -/
def used (v : Talk) : Nat :=
  match v.result with
  | none => 0
  | some (t,b) => t.child.gas - b.gasLeft

end Talk

section
variable [H : Hash]

/-- The calls of a frame in order, up to its end or to a call that never
    returns because it leaves the supported machine. -/
def talks : Nat → Process → List Talk
  | 0, _ => []
  | fuel+1, p => match step p with
    | .next q => match beginCall p with
      | .refused _ => ⟨p,none⟩ :: talks fuel q
      | _ => talks fuel q
    | .enter t => match run t.entry t.child with
      | none => []
      | some b => ⟨p,some (t,b)⟩ :: talks fuel (resume t b)
    | _ => []

/-- The call that never returns, and the frame that made it. -/
def stalled : Nat → Process → Option (Process × Call)
  | 0, _ => none
  | fuel+1, p => match step p with
    | .next q => stalled fuel q
    | .enter t => match run t.entry t.child with
      | none => some (p,t)
      | some b => stalled fuel (resume t b)
    | _ => none

end

/-! ### Phases -/

/-- What others may do with a contract. `idle` is the state between its calls.
    While it waits for another contract it is `busy`, and only the methods of a
    window can be entered. Without a window its storage need not make sense. -/
inductive Phase where
  | idle (s : Spec.State)
  | busy (w : Option Spec.Window)

def Phase.put (s : Spec.State) : Phase → Phase
  | .idle _ => .idle s
  | .busy none => .busy none
  | .busy (some w) => .busy (some {w with state := s})

/-- The methods that are open. Outside a call all are. -/
abbrev Doors := Option (List String)

/-- The meaning of an entry, given the open methods. -/
noncomputable def Package.turn (P : Package) (d : Doors) (s : Spec.State) (c : Spec.Ctx)
    (i : Spec.Input) : Spec.Flow :=
  match d with
  | none => P.spec.enter s c i
  | some ms => P.spec.reenter (some ⟨s,ms⟩) s c i

noncomputable def Package.flow (P : Package) (c : Spec.Ctx) (i : Spec.Input) : Phase → Spec.Flow
  | .idle s => P.turn none s c i
  | .busy none => .fail .empty
  | .busy (some w) => P.turn (some w.methods) w.state c i

/-- What a contract can learn about a call into it. -/
structure Genuine (me : Address) (c : Spec.Ctx) : Prop where
  self : c.self = me.val
  sender : c.sender < 2^160
  value : c.value < modulus
  balance : c.balance < modulus
  time : c.time < modulus

/-! The specification alone, without any machine. Proofs about a protocol start
    here. During a call the state changes only through the open methods. -/
mutual

/-- Finitely many successful entries. -/
inductive Package.Moves (P : Package) (me : Address) : Doors → Spec.State → Spec.State → Prop
  | refl (d : Doors) (s : Spec.State) : Moves P me d s s
  | step {d : Doors} {s t : Spec.State} {r : Spec.Outcome} (c : Spec.Ctx) (i : Spec.Input)
      (real : Genuine me c) (flow : Runs P me (P.turn d s c i) r) (rest : Moves P me d r.state t) :
      Moves P me d s t

/-- A successful end of a flow, whatever the other contracts answer. -/
inductive Package.Runs (P : Package) (me : Address) : Spec.Flow → Spec.Outcome → Prop
  | done (r : Spec.Outcome) : Runs P me (.done r) r
  /-- The specification ignores the state when nothing is open. -/
  | shut {q : Spec.Request} {k : Spec.State → Spec.Reply → Spec.Flow} (s : Spec.State)
      (a : Spec.Reply) {r : Spec.Outcome} (rest : Runs P me (k s a) r) :
      Runs P me (.call q none k) r
  | window {q : Spec.Request} {w : Spec.Window} {k : Spec.State → Spec.Reply → Spec.Flow}
      {s : Spec.State} (during : Moves P me (some w.methods) w.state s) (a : Spec.Reply)
      {r : Spec.Outcome} (rest : Runs P me (k s a) r) : Runs P me (.call q (some w) k) r

end

/-- One phase later, after any code has run. -/
inductive Package.Later (P : Package) (me : Address) : Phase → Phase → Prop
  | idle {s t : Spec.State} (moves : P.Moves me none s t) : Later P me (.idle s) (.idle t)
  | shut : Later P me (.busy none) (.busy none)
  | window {w : Spec.Window} {t : Spec.State} (moves : P.Moves me (some w.methods) w.state t) :
      Later P me (.busy (some w)) (.busy (some {w with state := t}))

def Package.lock (P : Package) (x : Account) : Nat :=
  match P.guard with
  | none => 0
  | some k => x.transient k

/-- The account of the contract in a phase. -/
structure Package.At (P : Package) [Hash] (asked : List Bytes) (x : Account) (φ : Phase) : Prop where
  code : x.code = P.runtime
  words : ∀ k, k < modulus → x.storage k < modulus
  brief : ∀ k, k < modulus → x.transient k < modulus
  phase : match φ with
    | .idle s => P.lock x = 0 ∧ Represents P.layout asked x.storage (P.cells s) ∧ Spec.Valid P.spec s
    | .busy none => P.lock x ≠ 0 ∧ P.windows.lookup (P.lock x) = none
    | .busy (some w) => P.lock x ≠ 0 ∧ P.windows.lookup (P.lock x) = some w.methods ∧
        Represents P.layout asked x.storage (P.cells w.state) ∧ Spec.Valid P.spec w.state

/-! ### One frame -/

/-- The calls of a frame entered in the phase `φ` are the requests of the flow,
    in order, with these answers. `g` is what remains of the flow afterwards. -/
inductive Package.Walk (P : Package) [Hash] (asked : List Bytes) (me : Address) (φ : Phase) :
    Spec.Flow → List Talk → Spec.Flow → Prop
  | nil (g : Spec.Flow) : Walk P asked me φ g [] g
  /-- A call that the machine refused had no effect and may be ignored. -/
  | skip {f g : Spec.Flow} {v : Talk} {rest : List Talk} (refused : v.result = none)
      (tail : Walk P asked me φ f rest g) : Walk P asked me φ f (v :: rest) g
  /-- Every entry is closed meanwhile. A static call may leave them open if the
      frame has not changed anything yet, because only views can be used then. -/
  | shut {q : Spec.Request} {k : Spec.State → Spec.Reply → Spec.Flow} {v : Talk} {rest : List Talk}
      {g : Spec.Flow} (s : Spec.State) (asks : v.asks = Abi.sent q)
      (phase : ∀ t b, v.result = some (t,b) → P.At asked (account me t.entry) (.busy none) ∨
        (t.child.readOnly = true ∧ P.At asked (account me t.entry) φ))
      (tail : Walk P asked me φ (k s (v.reply q)) rest g) :
      Walk P asked me φ (.call q none k) (v :: rest) g
  | window {q : Spec.Request} {w : Spec.Window} {k : Spec.State → Spec.Reply → Spec.Flow}
      {v : Talk} {rest : List Talk} {g : Spec.Flow} {s : Spec.State} (asks : v.asks = Abi.sent q)
      (phase : ∀ t b, v.result = some (t,b) → P.At asked (account me t.entry) (.busy (some w)))
      (moves : P.Moves me (some w.methods) w.state s)
      (back : P.At asked (account me v.after) (.busy (some {w with state := s})))
      (tail : Walk P asked me φ (k s (v.reply q)) rest g) :
      Walk P asked me φ (.call q (some w) k) (v :: rest) g

/-- Nothing but the storage of one account changed, and `own` was logged. -/
structure Alone (me : Address) (j k : State) (own : List EVM.Storage.Log) : Prop where
  code : k.ledger.code = j.ledger.code
  balance : k.ledger.balance = j.ledger.balance
  nonce : k.ledger.nonce = j.ledger.nonce
  time : k.ledger.state.timestamp = j.ledger.state.timestamp
  others : ∀ b, b ≠ me → k.ledger.state.current b = j.ledger.state.current b ∧
    k.ledger.state.transient b = j.ledger.state.transient b
  logs : k.ledger.state.logs = j.ledger.state.logs ++ own

/-- Whatever else changed in a frame, the called contracts did it. `own` are
    the logs of the frame itself. -/
inductive Threads (me : Address) : State → List Talk → List EVM.Storage.Log → State → Prop
  | last {j k : State} {own : List EVM.Storage.Log} (alone : Alone me j k own) : Threads me j [] own k
  | skip {j k : State} {v : Talk} {rest : List Talk} {own : List EVM.Storage.Log}
      (refused : v.result = none) (tail : Threads me j rest own k) : Threads me j (v :: rest) own k
  | call {j k : State} {v : Talk} {rest : List Talk} {own more : List EVM.Storage.Log}
      (alone : Alone me j v.parent.journal own) (tail : Threads me v.after rest more k) :
      Threads me j (v :: rest) (own ++ more) k

/-- Each contract gets all the gas that the frame itself does not need, less
    the 64th part that the machine holds back. -/
def Fed (gas claim : Nat) : List Talk → Prop
  | [] => True
  | v :: rest => (∀ t b, v.result = some (t,b) → (gas-claim) - (gas-claim)/64 ≤ t.child.gas) ∧
    Fed (gas - v.used) claim rest

/-- The only outcomes of an own frame in the phase `φ`, and the phase after it.
    There is no other way to fail than those listed here. -/
inductive Package.Acts (P : Package) [Hash] (asked : List Bytes) (j : State) (f : Frame) (φ : Phase)
    (vs : List Talk) (a : Outcome) : Phase → Prop
  /-- Too little gas, not counting what the called contracts used. -/
  | short (low : f.gas < P.claim f.data + (vs.map Talk.used).sum) (exit : a.exit = .exception)
      (back : a.pending = j) : Acts P asked j f φ vs a φ
  /-- A method that is not declared as a view was called statically. -/
  | static (ro : f.readOnly = true) (writes : writes P.spec (Abi.input P.spec f.data) = true)
      (exit : a.exit = .exception) (back : a.pending = j) : Acts P asked j f φ vs a φ
  /-- The specification fails, for this reason. As in `Flow.Permits` the
      failure may be noticed early or late. -/
  | failed (why : Spec.Failure) (n : Nat) (g : Spec.Flow)
      (walk : P.Walk asked f.owner φ (P.flow (ctx j f) (Abi.input P.spec f.data) φ) (vs.take n) g)
      (fails : g.Fails why) (exit : a.exit = .reverted (Abi.failure P.spec why))
      (back : a.pending = j) : Acts P asked j f φ vs a φ
  | done (r : Spec.Outcome)
      (walk : P.Walk asked f.owner φ (P.flow (ctx j f) (Abi.input P.spec f.data) φ) vs (.done r))
      (exit : a.exit = .returned
        (Abi.encode (Abi.outputs P.spec (Abi.input P.spec f.data)) r.values))
      (threads : Threads f.owner j vs (r.logs.map (Abi.log P.spec f.owner.val)) a.pending)
      (transient : a.pending.ledger.state.transient f.owner = j.ledger.state.transient f.owner) :
      Acts P asked j f φ vs a (φ.put r.state)

/-- What the contract relies on during a call, and what it gives to others. -/
def Package.rules (P : Package) [Hash] (asked : List Bytes) (me : Address) : Rules where
  Inv x := ∃ φ, P.At asked x φ
  Rel x y := y.transient = x.transient ∧ ∀ φ, P.At asked x φ → ∃ ψ, P.At asked y ψ ∧ P.Later me φ ψ ∧
    (φ = .busy none → y.storage = x.storage)
  Meets j f a := (∃ φ, P.At asked (account me j) φ) ∧ ∀ φ, P.At asked (account me j) φ →
    ∃ ψ, P.Acts asked j f φ (talks (f.gas+1) (start j f)) a ψ ∧ P.At asked (account me a.pending) ψ

/-- One entry of an own frame, for every hash and every phase. -/
structure Package.Entry (P : Package) [H : Hash] (asked : List Bytes) (me : Address) (j : State)
    (f : Frame) (φ : Phase) : Prop where
  own : Own me f
  native : precompile me = false
  sane : Sane j f
  at_ : P.At asked (account me j) φ
  known : ∀ b ∈ hashed j (start j f), b ∈ asked
  safe : ¬ Collides H P.layout.fieldBits asked
  /-- Every call keeps the account within the rules, whoever is called. -/
  rely : Rely me asked (P.rules asked me) f.gas

/-- The frame never ends because a contract it calls leaves the supported
    machine. The call is the next request of the specification. -/
def Package.Waits (P : Package) [Hash] (asked : List Bytes) (me : Address) (j : State) (f : Frame)
    (φ : Phase) : Prop :=
  ∃ q w k p t, stalled (f.gas+1) (start j f) = some (p,t) ∧ (Talk.mk p none).asks = Abi.sent q ∧
    P.Walk asked me φ (P.flow (ctx j f) (Abi.input P.spec f.data) φ) (talks (f.gas+1) (start j f))
      (.call q w k)

/-- The certificate of the runtime, proved from its bytes. -/
structure Package.Frames (P : Package) : Prop where
  acts : ∀ [Hash] {asked me j f φ a}, P.Entry asked me j f φ → run j f = some a →
    ∃ ψ, P.Acts asked j f φ (talks (f.gas+1) (start j f)) a ψ ∧ P.At asked (account me a.pending) ψ
  /-- Also the calls of a frame that fails in the end are made in a phase. -/
  calls : ∀ [Hash] {asked me j f φ a}, P.Entry asked me j f φ → run j f = some a →
    Fed f.gas (P.claim f.data) (talks (f.gas+1) (start j f)) ∧
    ∀ v ∈ talks (f.gas+1) (start j f), ∀ t b, v.result = some (t,b) →
      Routed me t.child ∧ ∃ χ, P.At asked (account me t.entry) χ
  /-- The frame always finishes, unless a contract it has to call does not. -/
  total : ∀ [Hash] {asked me j f φ}, P.Entry asked me j f φ → run j f = none →
    P.Waits asked me j f φ

/-! ### Closure over all call trees -/

section
variable {P : Package} {me : Address}

theorem Package.Moves.trans {d : Doors} {s t u : Spec.State} :
    P.Moves me d s t → P.Moves me d t u → P.Moves me d s u
  | .refl _ _, h => h
  | .step c i real flow rest, h => .step c i real flow (rest.trans h)

theorem Package.Later.refl : ∀ φ, P.Later me φ φ
  | .idle _ => .idle (.refl _ _)
  | .busy none => .shut
  | .busy (some _) => .window (.refl _ _)

theorem Package.Later.trans {φ ψ χ : Phase} (a : P.Later me φ ψ) (b : P.Later me ψ χ) :
    P.Later me φ χ := by
  cases a with
  | idle m => cases b with | idle n => exact .idle (m.trans n)
  | shut => exact b
  | window m => cases b with | window n => exact .window (m.trans n)

variable [H : Hash] {asked : List Bytes} {j entry : State} {f : Frame} {a : Outcome} {φ ψ : Phase}
  {p : Process}

theorem Package.Walk.runs {g h : Spec.Flow} {vs : List Talk} {r : Spec.Outcome}
    (walk : P.Walk asked me φ g vs h) (rest : P.Runs me h r) : P.Runs me g r := by
  induction walk with
  | nil => exact rest
  | skip _ _ ih => exact ih rest
  | shut s _ _ _ ih => exact .shut s _ (ih rest)
  | window _ _ moves _ _ ih => exact .window moves _ (ih rest)

theorem Package.Walk.failed {g h : Spec.Flow} {vs : List Talk} (walk : P.Walk asked me φ g vs h)
    {why : Spec.Failure} (e : g = .fail why) : h = .fail why := by
  induction walk with
  | nil => exact e
  | skip _ _ ih => exact ih e
  | shut | window => cases e

theorem Package.Walk.skips (g : Spec.Flow) : ∀ vs : List Talk, (∀ v ∈ vs, v.result = none) →
    P.Walk asked me φ g vs g
  | [], _ => .nil g
  | v :: vs, h => .skip (h v List.mem_cons_self)
    (skips g vs fun u m => h u (List.mem_cons_of_mem _ m))

/-- The matching agrees with `Flow.after`, the meaning of a flow in the
    specification language. -/
theorem Package.Walk.after {g h : Spec.Flow} {vs : List Talk} (walk : P.Walk asked me φ g vs h) :
    ∃ xs, g.after xs = some h := by
  induction walk with
  | nil g => exact ⟨[],by cases g <;> rfl⟩
  | skip _ _ ih => exact ih
  | @shut q k v _ _ s _ _ _ ih =>
    obtain ⟨xs,e⟩ := ih
    exact ⟨⟨q,v.reply q,s⟩ :: xs,by rw [Spec.Flow.after,ite_eq_left rfl]; exact e⟩
  | @window q w k v _ _ s _ _ _ _ _ ih =>
    obtain ⟨xs,e⟩ := ih
    exact ⟨⟨q,v.reply q,s⟩ :: xs,by rw [Spec.Flow.after,ite_eq_left rfl]; exact e⟩

/-- What one frame does to the contract is a step of the specification. -/
theorem Package.Acts.later {vs : List Talk} (h : P.Acts asked j f φ vs a ψ) (own : f.owner = me)
    (sane : Sane j f) : P.Later me φ ψ ∧ (φ = .busy none → a.pending = j) ∧
      a.pending.ledger.state.transient me = j.ledger.state.transient me := by
  subst own
  cases h with
  | short _ _ back => exact ⟨.refl _,fun _ => back,by rw [back]⟩
  | static _ _ _ back => exact ⟨.refl _,fun _ => back,by rw [back]⟩
  | failed _ _ _ _ _ _ back => exact ⟨.refl _,fun _ => back,by rw [back]⟩
  | done r walk _ _ transient =>
    have real : Genuine f.owner (ctx j f) := ⟨rfl,f.sender.isLt,sane.value,
      Nat.lt_of_le_of_lt (le_supply _ _) sane.ether,j.ledger.state.timestamp.isLt⟩
    have runs := walk.runs (.done r)
    match φ with
    | .idle s => exact ⟨.idle (.step _ _ real runs (.refl _ _)),nofun,transient⟩
    | .busy none => exact absurd (walk.failed rfl) nofun
    | .busy (some w) => exact ⟨.window (.step _ _ real runs (.refl _ _)),nofun,transient⟩

omit H in
private theorem at_credit [Hash] {x : Account} (h : P.At asked x φ) (v : Nat) :
    P.At asked (x.credit v) φ := ⟨h.code,h.words,h.brief,h.phase⟩

theorem children_talks {n : Nat} (low : p.env.gas < n) (done : eval entry p = some a) :
    ∀ t ∈ children entry n p, ∃ v ∈ talks n p, ∃ b, v.result = some (t,b) := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    rw [children,talks]
    cases act : step p with
    | unsupported => exact fun _ m => absurd m List.not_mem_nil
    | halt => exact fun _ m => absurd m List.not_mem_nil
    | next q =>
      have := next_lt act
      rw [eval_next act] at done
      intro t m
      obtain ⟨v,mem,b,e⟩ := ih (by omega) done t m
      dsimp only
      split
      · exact ⟨v,List.mem_cons_of_mem _ mem,b,e⟩
      · exact ⟨v,mem,b,e⟩
    | enter t =>
      have came := entered_step act
      rw [eval_enter came] at done
      cases ran : run t.entry t.child with
      | none => rw [ran] at done; contradiction
      | some b =>
        rw [ran] at done
        have less : (resume t b).env.gas < p.env.gas := World.Calls.decrease came (a := b) (metered ran)
        intro u m
        simp only [ran] at m ⊢
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨_,List.mem_cons_self,b,rfl⟩
        · obtain ⟨v,mem,c,e⟩ := ih (by omega) done u m
          exact ⟨v,List.mem_cons_of_mem _ mem,c,e⟩

/-- A frame without observations made no call that the machine accepted. -/
theorem talks_quiet {n : Nat} (low : p.env.gas < n) (done : eval entry p = some a)
    (quiet : a.observed = []) : ∀ v ∈ talks n p, v.result = none := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    rw [talks]
    cases act : step p with
    | unsupported => exact fun _ m => absurd m List.not_mem_nil
    | halt => exact fun _ m => absurd m List.not_mem_nil
    | next q =>
      have := next_lt act
      rw [eval_next act] at done
      dsimp only
      split
      · intro v m
        rcases List.mem_cons.mp m with rfl | m
        · rfl
        · exact ih (by omega) done v m
      · exact ih (by omega) done
    | enter t =>
      have none_ := children_quiet low done quiet
      rw [children,act] at none_
      cases none_

/-- One entry into the code settles every call tree in every world. -/
theorem Package.Frames.disciplined (cert : P.Frames) (native : precompile me = false)
    (safe : ¬ Collides H P.layout.fieldBits asked) : Disciplined me asked (P.rules asked me) where
  refl x := ⟨rfl,fun φ h => ⟨φ,h,.refl φ,fun _ => rfl⟩⟩
  trans := fun ⟨e,one⟩ ⟨g,two⟩ => ⟨g.trans e,fun φ h => by
    obtain ⟨ψ,hψ,a,x⟩ := one φ h
    obtain ⟨χ,hχ,b,y⟩ := two ψ hψ
    refine ⟨χ,hχ,a.trans b,fun z => ?_⟩
    subst z
    cases a
    exact (y rfl).trans (x rfl)⟩
  credit := fun v ⟨φ,h⟩ => ⟨⟨φ,at_credit h v⟩,rfl,fun ψ k => ⟨ψ,at_credit k v,.refl ψ,fun _ => rfl⟩⟩
  frame := by
    intro j f a own sane ⟨φ₀,h₀⟩ known ran rely
    have entry (φ : Phase) (h : P.At asked (account me j) φ) : P.Entry asked me j f φ :=
      ⟨own,native,sane,h,known,safe,rely⟩
    have each (φ : Phase) (h : P.At asked (account me j) φ) := cert.acts (entry φ h) ran
    obtain ⟨ψ₀,acts₀,after₀⟩ := each φ₀ h₀
    refine ⟨⟨⟨φ₀,h₀⟩,each⟩,fun t m => ?_,⟨ψ₀,after₀⟩,(acts₀.later own.1 sane).2.2,fun φ h => ?_⟩
    · obtain ⟨v,mem,b,e⟩ := children_talks (Nat.lt_succ_self _) (run_eval ran) t m
      exact (cert.calls (entry φ₀ h₀) ran).2 v mem t b e
    · obtain ⟨ψ,acts,after⟩ := each φ h
      have ⟨later,same,_⟩ := acts.later own.1 sane
      exact ⟨ψ,after,later,fun e => by rw [same e]⟩

end
end Hence.Core
