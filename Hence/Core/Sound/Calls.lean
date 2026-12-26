import Hence.Core.Sound.Create
import Hence.Core.Exec.Statement
import Hence.Core.Spec.Keys

/-! What a certificate says about a frame that calls or creates other contracts.

The specification is a flow. Its external requests are matched one by one with
the CALL and CREATE instructions the frame executes. Between them the frame
changes its own storage only, and during them the account is in a phase that
tells which entries are open. A frame without either is the special case of an
empty list.

The outer frame of a transaction runs on `LocalCreate.run`, the machine with
CREATE. Below it only the ordinary machine is modelled, which stops there. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

/-! ### Requests and replies on the wire -/

namespace Abi

/-- The CALL a request stands for: kind, target and calldata. A view is called
    statically. Creations are not calls, and neither kind, target nor calldata says how much gas a send names, so a send
    with `gas` is left to `Package.Sends`. -/
def sent : Spec.Request → Option (Kind × Nat × Bytes)
  | .call target value sig args _ => some (if sig.view then .staticCall else .call value,target,
      EVM.write 4 (EVM.methodID sig.canonical) ++ encode sig.inputs args)
  | .send target value none => some (.call value,target,[])
  | .send _ _ (some _) => none
  | .create .. => none

/-- Return data by its output types. An acknowledgement may be empty. -/
def results (outs : List Spec.Slot) (data : Bytes) : Option (List Nat) :=
  if data = [] ∧ outs.map (·.wire) = [.ack] ∧ (Spec.flat outs).length = 1 then some [1]
  else if data.length < 32 * words outs then none
  else some (values (Spec.flat outs)
    ((List.range (words outs)).map fun i => EVM.read 32 (data.drop (32*i))))

/-- What the caller makes of the end of a call. Old code cuts the values of an answer to their types, see `Spec.Decoding`. `code` is the code of the target
    after the call. A contract that reverts can say why, with any bytes. All other
    failures say nothing: without gas or with INVALID it returns no data, and an
    answer of the wrong form is no reason. Like in Solidity a method call to an address
    without code has failed, although the machine reports success. Only an answer with the
    results that the method declares proves that somebody is there, for example
    a precompiled contract. -/
def reply (code : Bytes) : Spec.Request → Exit → Spec.Reply
  | .call _ _ sig _ _, .returned data =>
    if code = [] ∧ (data = [] ∨ sig.outputs = []) then .failed []
    else ((results sig.outputs data).map fun vs => .returned (cuts sig.wide sig.outputs vs)).getD (.failed [])
  | .send .., .returned _ => .returned []
  | _, .reverted data => .failed data
  | _, _ => .failed []

end Abi

/-- How a CALL or CREATE went. -/
inductive Event where
  /-- No call was made: the depth limit, or not enough ether. -/
  | refused
  | called (t : Call) (b : Outcome)
  /-- A contract that the machine itself contains has answered, see `World.Calls.builtin`. It runs no code, calls
      nobody and changes nothing. -/
  | answered (t : Call) (b : Outcome)
  /-- The frame after CREATE. The new address, or zero, is on its stack. -/
  | created (q : Process)

/-- One CALL or CREATE instruction of a frame and its result. -/
structure Talk where
  parent : Process
  result : Event

namespace Talk

/-- What a CALL asks for, read from the stack and memory. -/
def asks (v : Talk) : Option (Kind × Nat × Bytes) :=
  match parse (((image v.parent)[v.parent.cpu.pc]?).getD 0) v.parent.cpu.stack with
  | .call m => some (m.kind,m.target.val,
      EVM.slice (EVM.slice v.parent.cpu.memory 0 (m.memorySize v.parent.cpu.memory)) m.inOffset m.inSize)
  | _ => none

/-- The gas that a CALL names. The other contract gets at most this and the stipend. -/
def named (v : Talk) : Option Nat :=
  match parse (((image v.parent)[v.parent.cpu.pc]?).getD 0) v.parent.cpu.stack with
  | .call m => some m.requested
  | _ => none

/-- A send without `gas` names at least the gas that the frame has, so it passes on all that the machine lets go. One with
    `gas` names at most so much. -/
def Capped (v : Talk) : Option Nat → Prop
  | none => ∀ r, v.named = some r → v.parent.env.gas ≤ r
  | some g => ∃ r, v.named = some r ∧ r ≤ g

/-- A send without calldata that names at most one of these amounts of gas. -/
def Pays (v : Talk) (caps : List Nat) : Prop :=
  (∃ k t, v.asks = some (k,t,[])) ∧ ∃ r, v.named = some r ∧ ∃ g ∈ caps, r ≤ g

/-- What a CREATE asks for: ether and initcode. -/
def makes (v : Talk) : Option (Nat × Bytes) :=
  match v.result, v.parent.cpu.stack with
  | .created _, value :: off :: size :: _ => some (value,EVM.slice v.parent.cpu.memory off size)
  | _, _ => none

/-- The gas a CREATE shares with the constructor. -/
def budget (v : Talk) : Nat :=
  match v.parent.cpu.stack with
  | _ :: off :: size :: _ => v.parent.env.gas - LocalCreate.cost v.parent.cpu.memory off size
  | _ => 0

/-- The gas the other contract starts with. -/
def given (v : Talk) : Nat :=
  match v.result with
  | .refused => 0
  | .called t _ | .answered t _ => t.child.gas
  | .created _ => v.budget - v.budget/64

def reply (v : Talk) (q : Spec.Request) : Spec.Reply :=
  match v.result, q with
  | .called t b, _ | .answered t b, _ => Abi.reply (b.pending.ledger.code t.child.codeAt) q b.exit
  | .created p, .create .. =>
    match p.cpu.stack with
    | [] | 0 :: _ => .failed p.returnData
    | a :: _ => .returned [a]
  | _, _ => .failed []

/-- The world in which the frame goes on. -/
def after (v : Talk) : State :=
  match v.result with
  | .refused => v.parent.journal
  | .called t b => (resume t b).journal
  | .answered t b => (finishCall t b).journal
  | .created q => q.journal

/-- The gas the other contract used up. -/
def used (v : Talk) : Nat :=
  match v.result with
  | .refused => 0
  | .called t b | .answered t b => t.child.gas - b.gasLeft
  | .created q => v.budget - q.env.gas

/-- The world after the last of these calls, or `j` if there is none. -/
def last (j : State) : List Talk → State
  | [] => j
  | v :: vs => last v.after vs

/-- Nobody else ran, so nothing has changed, and nobody could enter this contract meanwhile. -/
def Idle (v : Talk) : Prop := v.result = .refused ∨ ∃ t b, v.result = .answered t b

end Talk

/-! ### Libraries -/

def LibraryAt.place (L : LibraryAt) : Address := Fin.ofNat _ L.address

/-- The library that this call asks: it is a STATICCALL to the address of the library, from one of the places
    named for it. A call of the same address from another place is a call like any other, and so is a call of
    anybody else from these places. -/
def Package.library (P : Package) (v : Talk) : Option LibraryAt :=
  match v.asks with
  | some (.staticCall,target,_) =>
    P.libraries.find? fun L => L.calls.contains v.parent.cpu.pc && decide (target = L.place.val)
  | _ => none

/-- The talks with other contracts. A library is a part of this one, so the specification does not
    mention it. -/
def Package.foreign (P : Package) (vs : List Talk) : List Talk := vs.filter fun v => (P.library v).isNone

/-- When this call began, the bytes of the library stood at its address, and the exact machine ran them.
    Nothing is said about the result. That storage consists of words is a fact of every EVM. -/
structure LibraryAt.Serves (L : LibraryAt) [Hash] (t : Call) (b : Outcome) : Prop where
  code : t.entry.ledger.code (Fin.ofNat _ L.address) = L.runtime
  words : ∀ k, k < modulus → t.entry.ledger.state.current (Fin.ofNat _ L.address) k < modulus
  brief : ∀ k, k < modulus → t.entry.ledger.state.transient (Fin.ofNat _ L.address) k < modulus
  ran : run t.entry t.child = some b

/-- When this call began, the account of the library had no code. The machine then answers with success and
    without data. -/
structure LibraryAt.Absent (L : LibraryAt) [Hash] (t : Call) (b : Outcome) : Prop where
  code : t.entry.ledger.code (Fin.ofNat _ L.address) = []
  ran : run t.entry t.child = some b

/-- Whenever a library was asked, it was there or its account was empty. If the account holds other code, then
    nothing is claimed. -/
def Package.Served (P : Package) [Hash] (vs : List Talk) : Prop :=
  ∀ v ∈ vs, ∀ L, P.library v = some L → ∀ t b, v.result = .called t b → L.Serves t b ∨ L.Absent t b

/-- This talk asked a library whose account was empty. -/
def Package.Deserted (P : Package) [Hash] (v : Talk) : Prop :=
  ∃ L t b, P.library v = some L ∧ v.result = .called t b ∧ L.Absent t b

section
variable {P : Package}

/-- The first with one property is also the first with both, if it has the other one. -/
private theorem find_both {p q : α → Bool} {xs : List α} {a : α} (h : xs.find? p = some a) (more : q a = true) :
    xs.find? (fun x => p x && q x) = some a := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.find?_cons] at h ⊢
    cases e : p x with
    | false => rw [e] at h; exact ih h
    | true => rw [e] at h; cases h; rw [more]; rfl

theorem Package.library_mem {v : Talk} {L : LibraryAt} (h : P.library v = some L) : L ∈ P.libraries := by
  unfold Package.library at h
  split at h
  · exact List.mem_of_find?_eq_some h
  · cases h

/-- No library is asked from a place that none of them names. -/
theorem Package.library_none {v : Talk} (h : P.libraries.find? (·.calls.contains v.parent.cpu.pc) = none) : P.library v = none := by
  unfold Package.library
  split
  · refine List.find?_eq_none.mpr fun L m => ?_
    have := List.find?_eq_none.mp h L m
    simp only [Bool.and_eq_true]
    exact fun e => this e.1
  · rfl

theorem Package.library_some {v : Talk} {L : LibraryAt} (h : P.libraries.find? (·.calls.contains v.parent.cpu.pc) = some L)
    (asks : ∃ input, v.asks = some (.staticCall,L.place.val,input)) : P.library v = some L := by
  obtain ⟨_,asks⟩ := asks
  unfold Package.library
  rw [asks]
  exact find_both h (decide_eq_true rfl)

theorem Package.foreign_append (vs ws : List Talk) : P.foreign (vs ++ ws) = P.foreign vs ++ P.foreign ws :=
  List.filter_append ..

theorem Package.foreign_mem {vs : List Talk} {v : Talk} (h : v ∈ P.foreign vs) : v ∈ vs := (List.mem_filter.mp h).1

theorem Package.foreign_none (none_ : P.libraries = []) (vs : List Talk) : P.foreign vs = vs :=
  List.filter_eq_self.mpr fun v _ => by rw [P.library_none (by rw [none_]; rfl)]; rfl

theorem Package.foreign_keep {v : Talk} (h : P.library v = none) (vs : List Talk) : P.foreign (v :: vs) = v :: P.foreign vs :=
  List.filter_cons_of_pos (by rw [h]; rfl)

theorem Package.foreign_drop {v : Talk} {L : LibraryAt} (h : P.library v = some L) (vs : List Talk) :
    P.foreign (v :: vs) = P.foreign vs :=
  List.filter_cons_of_neg (by rw [h]; nofun)

variable [Hash]

theorem Package.Served.right {vs ws : List Talk} (h : P.Served (vs ++ ws)) : P.Served ws :=
  fun v m => h v (List.mem_append_right _ m)

theorem Package.Served.left {vs ws : List Talk} (h : P.Served (vs ++ ws)) : P.Served vs :=
  fun v m => h v (List.mem_append_left _ m)

theorem Package.Served.none (none_ : P.libraries = []) (vs : List Talk) : P.Served vs :=
  fun v _ L h => by rw [P.library_none (by rw [none_]; rfl)] at h; cases h

end

section
variable [H : Hash]

/-- The calls and creations of a frame in order, up to its end or to a call
    that never returns because it leaves the supported machine. -/
def talks : Nat → Process → List Talk
  | 0, _ => []
  | fuel+1, p => match LocalCreate.step p with
    | .next q =>
      if Creates p then ⟨p,.created q⟩ :: talks fuel q else
      match beginCall p with
      | .refused _ => ⟨p,.refused⟩ :: talks fuel q
      | .answered t b => ⟨p,.answered t b⟩ :: talks fuel q
      | _ => talks fuel q
    | .enter t => match run t.entry t.child with
      | none => []
      | some b => ⟨p,.called t b⟩ :: talks fuel (resume t b)
    | _ => []

/-- The frame at the call that never returns. -/
def stalled : Nat → Process → Option Process
  | 0, _ => none
  | fuel+1, p => match LocalCreate.step p with
    | .next q => stalled fuel q
    | .enter t => match run t.entry t.child with
      | none => some p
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

/-- What is open during a call that leaves these methods open. Without a lock nothing can be closed, so all is open. -/
def Package.doors (P : Package) (ms : List String) : Doors := if P.guard = none then none else some ms

/-- Without a lock every method stays open during a call, and so does plain ether. So a specification has to name them all, and
    `receive` too if there is one. -/
def Package.Names (P : Package) (ms : List String) : Prop := P.guard = none → ∀ m ∈ P.spec.methods ++ P.spec.receive.toList, m.name ∈ ms

/-- What a call that leaves methods open looks like for others. A contract with a lock is busy. One without a lock
    looks as if it rested, in the state that the specification shows at this call. -/
def Package.waiting (P : Package) (w : Spec.Window) : Phase := if P.guard = none then .idle w.state else .busy (some w)

noncomputable def Package.flow (P : Package) (c : Spec.Ctx) (i : Spec.Input) : Phase → Spec.Flow
  | .idle s => P.turn none s c i
  | .busy none => .fail .empty
  | .busy (some w) => P.turn (some w.methods) w.state c i

/-- What a contract can learn about a call into it, in a block of the time `now`. -/
structure Genuine (me : Address) (now : Nat) (c : Spec.Ctx) : Prop where
  self : c.self = me.val
  sender : c.sender < 2^160
  value : c.value < modulus
  balance : c.balance < modulus
  time : c.time = now
  limit : now < modulus
  /-- The caller pays before the call starts. -/
  funds : c.value ≤ c.balance

/-! The specification alone, without any machine. Proofs about a protocol start
    here. During a call the state changes only through the open methods. A
    transaction belongs to one block, so all its entries see the same time. -/
mutual

/-- Finitely many successful entries in one transaction. Each of them finds the contract with the ether that the source
    promises, not counting what it pays itself. -/
inductive Package.Moves (P : Package) (me : Address) (now : Nat) : Doors → Spec.State → Spec.State → Prop
  | refl (d : Doors) (s : Spec.State) : Moves P me now d s s
  | step {d : Doors} {s t : Spec.State} {r : Spec.Outcome} (c : Spec.Ctx) (i : Spec.Input)
      (real : Genuine me now c) (ether : P.spec.Backs s (c.balance - c.value)) (flow : Runs P me now (P.turn d s c i) r)
      (rest : Moves P me now d r.state t) : Moves P me now d s t

/-- A successful end of a flow, whatever the other contracts answer. -/
inductive Package.Runs (P : Package) (me : Address) (now : Nat) : Spec.Flow → Spec.Outcome → Prop
  | done (r : Spec.Outcome) : Runs P me now (.done r) r
  /-- The specification ignores the state when nothing is open. -/
  | shut {q : Spec.Request} {k : Spec.State → Spec.Reply → Spec.Flow} (s : Spec.State)
      (a : Spec.Reply) {r : Spec.Outcome} (rest : Runs P me now (k s a) r) :
      Runs P me now (.call q none k) r
  | window {q : Spec.Request} {w : Spec.Window} {k : Spec.State → Spec.Reply → Spec.Flow}
      {s : Spec.State} (during : Moves P me now (P.doors w.methods) w.state s) (a : Spec.Reply)
      {r : Spec.Outcome} (rest : Runs P me now (k s a) r) : Runs P me now (.call q (some w) k) r

end

/-- A state that a flow shows at one of its calls, whatever the other contracts answer and do before. -/
inductive Package.AtCall (P : Package) (me : Address) (now : Nat) : Spec.Flow → Spec.State → Prop
  | here {q : Spec.Request} {w : Spec.Window} {k : Spec.State → Spec.Reply → Spec.Flow} :
      AtCall P me now (.call q (some w) k) w.state
  | shut {q : Spec.Request} {k : Spec.State → Spec.Reply → Spec.Flow} (s : Spec.State) (a : Spec.Reply) {t : Spec.State}
      (rest : AtCall P me now (k s a) t) : AtCall P me now (.call q none k) t
  | window {q : Spec.Request} {w : Spec.Window} {k : Spec.State → Spec.Reply → Spec.Flow} {s : Spec.State}
      (during : P.Moves me now (P.doors w.methods) w.state s) (a : Spec.Reply) {t : Spec.State}
      (rest : AtCall P me now (k s a) t) : AtCall P me now (.call q (some w) k) t

/-- One phase later, after any code has run in the same transaction. -/
inductive Package.Later (P : Package) (me : Address) (now : Nat) : Phase → Phase → Prop
  | idle {s t : Spec.State} (moves : P.Moves me now none s t) : Later P me now (.idle s) (.idle t)
  | shut : Later P me now (.busy none) (.busy none)
  | window {w : Spec.Window} {t : Spec.State} (moves : P.Moves me now (some w.methods) w.state t) :
      Later P me now (.busy (some w)) (.busy (some {w with state := t}))

def Package.lock (P : Package) (x : Account) : Nat :=
  match P.guard with
  | none => 0
  | some k => x.transient k

/-- The state that others can see in this phase. There is none while a call leaves no method open. -/
def Phase.state? : Phase → Option Spec.State
  | .idle s => some s
  | .busy w => w.map (·.state)

/-- The account of the contract in a phase. -/
structure Package.At (P : Package) [Hash] (asked : List Bytes) (x : Account) (φ : Phase)
    (left : Nat → Nat := fun _ => 0) : Prop where
  code : P.Image x.code
  /-- The fields in the code are those of the state. -/
  fixed : ∀ s, φ.state? = some s → P.Fixed x.code s
  words : ∀ k, k < modulus → x.storage k < modulus
  brief : ∀ k, k < modulus → x.transient k < modulus
  /-- The contract keeps nothing in the transient storage besides its lock. -/
  quiet : ∀ k, P.guard ≠ some k → x.transient k = 0
  /-- No entry has a value whose keys are not of the types of its table. -/
  keyed : ∀ s, φ.state? = some s → Spec.Keyed P.spec s
  phase : match (generalizing := false) φ with
    | .idle s => P.lock x = 0 ∧ Represents P.layout asked x.storage (P.cells s) left ∧ Spec.Valid P.spec s
    | .busy none => P.lock x ≠ 0 ∧ P.windows.lookup (P.lock x) = none
    | .busy (some w) => P.lock x ≠ 0 ∧ P.windows.lookup (P.lock x) = some w.methods ∧
        Represents P.layout asked x.storage (P.cells w.state) left ∧ Spec.Valid P.spec w.state
  /-- The ether is enough for what the source says about it. While a call leaves no method open, nothing is said. -/
  covered : ∀ s, φ.state? = some s → P.spec.Backs s x.balance

/-- Nobody else changes the storage of a contract that rests. A transaction may end meanwhile. -/
theorem Package.At.later {P : Package} [Hash] {asked : List Bytes} {x y : Account} {s : Spec.State} {left : Nat → Nat}
    (h : P.At asked x (.idle s) left) (code : y.code = x.code) (storage : y.storage = x.storage)
    (transient : y.transient = x.transient ∨ y.transient = fun _ => 0)
    (ether : P.spec.owes ≠ none → x.balance ≤ y.balance) : P.At asked y (.idle s) left := by
  obtain ⟨body,fixed,words,brief,quiet,keyed,⟨lock,stands,valid⟩,covered⟩ := h
  have none_ (k : Nat) (zero : x.transient k = 0) : y.transient k = 0 := by
    rcases transient with e | e <;> rw [e]
    exact zero
  refine ⟨by rw [code]; exact body,by rw [code]; exact fixed,by rw [storage]; exact words,?_,fun k other => none_ k (quiet k other),keyed,⟨?_,by rw [storage]; exact stands,valid⟩,
    fun s e o owes => (covered s e o owes).more (ether (by rw [owes]; nofun))⟩
  · rcases transient with e | e <;> rw [e]
    · exact brief
    · exact fun _ _ => Nat.two_pow_pos 256
  · unfold Package.lock at lock ⊢
    split
    · rfl
    next k eq => rw [eq] at lock; exact none_ k lock

/-- The lock tells whether a contract rests. -/
theorem Package.At.rests {P : Package} [Hash] {asked : List Bytes} {x : Account} {φ : Phase} {s : Spec.State}
    (h : P.At asked x φ) (rests : P.At asked x (.idle s)) : ∃ t, φ = .idle t := by
  have free := rests.phase.1
  match φ, h.phase with
  | .idle t, _ => exact ⟨t,rfl⟩
  | .busy none, h => exact absurd free h.1
  | .busy (some _), h => exact absurd free h.1

/-- Only a contract with a lock can look busy. -/
theorem Package.At.guarded {P : Package} [Hash] {asked : List Bytes} {x : Account} {w : Option Spec.Window}
    (h : P.At asked x (.busy w)) : P.guard ≠ none := fun free => by
  have zero : P.lock x = 0 := by unfold Package.lock; rw [free]
  match w, h.phase with
  | none, h => exact h.1 zero
  | some _, h => exact h.1 zero

theorem Package.doors_some {P : Package} (locked : P.guard ≠ none) (ms : List String) : P.doors ms = some ms :=
  ite_eq_right locked

theorem Package.doors_none {P : Package} (free : P.guard = none) (ms : List String) : P.doors ms = none := ite_eq_left free

theorem Package.waiting_some {P : Package} (locked : P.guard ≠ none) (w : Spec.Window) : P.waiting w = .busy (some w) :=
  ite_eq_right locked

theorem Package.waiting_none {P : Package} (free : P.guard = none) (w : Spec.Window) : P.waiting w = .idle w.state :=
  ite_eq_left free

/-- Others see the tables of the window, with a lock or without. -/
theorem Package.waiting_state (P : Package) (w : Spec.Window) : (P.waiting w).state? = some w.state := by
  unfold Package.waiting; split <;> rfl

/-- During such a call the storage makes sense, with a lock or without. -/
theorem Package.At.waits {P : Package} [Hash] {asked : List Bytes} {x : Account} {w : Spec.Window} {left : Nat → Nat}
    (h : P.At asked x (P.waiting w) left) :
    Represents P.layout asked x.storage (P.cells w.state) left ∧ Spec.Valid P.spec w.state ∧ Spec.Keyed P.spec w.state := by
  by_cases free : P.guard = none
  · rw [Package.waiting_none free] at h; exact ⟨h.phase.2.1,h.phase.2.2,h.keyed _ rfl⟩
  · rw [Package.waiting_some free] at h; exact ⟨h.phase.2.2.1,h.phase.2.2.2,h.keyed _ rfl⟩

/-- The fields in the code are those of the state that the call shows. -/
theorem Package.At.waits_fixed {P : Package} [Hash] {asked : List Bytes} {x : Account} {w : Spec.Window} {left : Nat → Nat}
    (h : P.At asked x (P.waiting w) left) : P.Fixed x.code w.state := by
  by_cases free : P.guard = none
  · rw [Package.waiting_none free] at h; exact h.fixed _ rfl
  · rw [Package.waiting_some free] at h; exact h.fixed _ rfl

/-- Whoever ran meanwhile, the state has changed as the open methods allow. -/
theorem Package.Later.waited {P : Package} {me : Address} {now : Nat} {w : Spec.Window} {ψ : Phase}
    (h : P.Later me now (P.waiting w) ψ) :
    ∃ t, ψ = P.waiting {w with state := t} ∧ P.Moves me now (P.doors w.methods) w.state t := by
  by_cases free : P.guard = none
  · rw [Package.waiting_none free] at h
    cases h with | @idle _ t moves => exact ⟨t,(Package.waiting_none free {w with state := t}).symm,by rw [Package.doors_none free]; exact moves⟩
  · rw [Package.waiting_some free] at h
    cases h with | @window _ t moves => exact ⟨t,(Package.waiting_some free {w with state := t}).symm,by rw [Package.doors_some free]; exact moves⟩

/-! ### One frame -/

/-- The instruction carries the request. A creation deploys the initcode that
    the package names, followed by the encoded arguments. -/
def Package.Sends (P : Package) (v : Talk) : Spec.Request → Prop
  | .create name inputs args value => ∃ init, P.children.lookup name = some init ∧
      v.makes = some (value,init ++ Abi.encode inputs args)
  | .send target value gas => v.asks = some (.call value,target,[]) ∧ v.Capped gas
  | q => v.asks = Abi.sent q

/-- The talks of a frame entered in the phase `φ` are the requests of the flow,
    in order, with these answers. `g` is what remains of the flow afterwards. -/
inductive Package.Walk (P : Package) [Hash] (asked : List Bytes) (me : Address) (now : Nat) (φ : Phase) :
    Spec.Flow → List Talk → Spec.Flow → Prop
  | nil (g : Spec.Flow) : Walk P asked me now φ g [] g
  /-- A call that the machine refused had no effect and may be ignored. The same is true if the machine itself has
      answered it: code can copy memory through address 4, and the specification does not have to say so. -/
  | skip {f g : Spec.Flow} {v : Talk} {rest : List Talk} (idle : v.Idle)
      (tail : Walk P asked me now φ f rest g) : Walk P asked me now φ f (v :: rest) g
  /-- Every entry is closed meanwhile. A static call may leave them open if the
      frame has not changed anything yet, because only views can be used then.
      A constructor cannot call anybody, so nothing is asked in that case. -/
  | shut {q : Spec.Request} {k : Spec.State → Spec.Reply → Spec.Flow} {v : Talk} {rest : List Talk}
      {g : Spec.Flow} (s : Spec.State) (sends : P.Sends v q)
      (phase : ∀ t b, v.result = .called t b → P.At asked (prior me t.entry t.child) (.busy none) ∨
        (t.child.readOnly = true ∧ P.At asked (prior me t.entry t.child) φ))
      (tail : Walk P asked me now φ (k s (v.reply q)) rest g) :
      Walk P asked me now φ (.call q none k) (v :: rest) g
  | window {q : Spec.Request} {w : Spec.Window} {k : Spec.State → Spec.Reply → Spec.Flow}
      {v : Talk} {rest : List Talk} {g : Spec.Flow} {s : Spec.State} (sends : P.Sends v q)
      (names : P.Names w.methods)
      (phase : ∀ t b, v.result = .called t b → P.At asked (prior me t.entry t.child) (P.waiting w))
      (moves : P.Moves me now (P.doors w.methods) w.state s)
      /- If the machine did not make the call, nobody can have come in. -/
      (still : (∀ t b, v.result ≠ .called t b) → s = w.state)
      (back : P.At asked (account me v.after) (P.waiting {w with state := s}))
      (tail : Walk P asked me now φ (k s (v.reply q)) rest g) :
      Walk P asked me now φ (.call q (some w) k) (v :: rest) g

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
      (idle : v.Idle) (tail : Threads me j rest own k) : Threads me j (v :: rest) own k
  | call {j k : State} {v : Talk} {rest : List Talk} {own more : List EVM.Storage.Log}
      (alone : Alone me j v.parent.journal own) (tail : Threads me v.after rest more k) :
      Threads me j (v :: rest) (own ++ more) k

/-- Each contract gets all the gas that the frame itself does not need, less
    the 64th part that the machine holds back. The claim includes the price of
    CREATE without the constructor. The one exception is a send that names at most one of the amounts `caps` of the
    specification (`Spec.caps`); a package without them has none. -/
def Fed (gas claim : Nat) (caps : List Nat) : List Talk → Prop
  | [] => True
  | v :: rest => (match v.result with
      | .refused | .answered _ _ => True
      | _ => (gas-claim) - (gas-claim)/64 ≤ v.given ∨ v.Pays caps) ∧
    Fed (gas - v.used) claim caps rest

/-- The only outcomes of an own frame in the phase `φ`, and the phase after it.
    There is no other way to fail than those listed here. `vs` are its talks. The specification mentions
    those with other contracts, `P.foreign vs`, but no calls of libraries. A frame that returns or reverts
    has used at most its bound and what the called contracts used (`paid`), however much gas it got. The gas
    of libraries is part of the bound. -/
inductive Package.Acts (P : Package) [Hash] (asked : List Bytes) (j : State) (f : Frame) (φ : Phase)
    (vs : List Talk) (a : Outcome) : Phase → Prop
  /-- Too little gas, not counting what the called contracts used. -/
  | short (low : f.gas < P.claim f.data + ((P.foreign vs).map Talk.used).sum) (exit : a.exit = .exception)
      (back : a.pending = j) : Acts P asked j f φ vs a φ
  /-- A method that is not declared as a view was called statically. -/
  | static (ro : f.readOnly = true) (writes : writes P.spec (Abi.input P.spec f.data) = true)
      (exit : a.exit = .exception) (back : a.pending = j) : Acts P asked j f φ vs a φ
  /-- A library got too little gas, could not be called or was not there, and the frame reverted without a reason.
      Only a contract with a library can end like this.

      The second case is the depth limit of the machine. It cannot happen in a real transaction, but this is
      a calculation on paper and not proved here. A call passes on at most 63/64 of the gas. So of the 2^24
      gas that a transaction may use (EIP-7825) at most 63 are left at the depth 1024, and the frame needs
      more than that to get to the call. A proof needs two facts that the histories do not contain: a
      transaction starts at the depth 0 with at most this gas, and in the code of others too each call
      leaves at least one 64th part of the gas behind. -/
  | unhelped (asks : P.libraries ≠ [])
      (why : f.gas < P.claim f.data + ((P.foreign vs).map Talk.used).sum ∨ 1024 ≤ j.depth ∨ ∃ v ∈ vs, P.Deserted v)
      (exit : a.exit = .reverted []) (back : a.pending = j)
      (paid : f.gas ≤ a.gasLeft + P.claim f.data + ((P.foreign vs).map Talk.used).sum) : Acts P asked j f φ vs a φ
  /-- The specification fails, for this reason. As in `Flow.Permits` the
      failure may be noticed early or late. Only with the reason `invalid` all gas is gone, see `Abi.exit`.

      Code may also look whether there is code at an address before it calls it, as solc did before 0.8.10. If there is
      none, it can fail without the call, and it fails as if the call had failed without data. What counts is the world
      in which the frame gives up, after the last call that it made of anybody: code can appear at the address during such
      a call, so an earlier look says nothing. The contracts that are built into the machine have no code either, so such
      code never calls them. -/
  | failed (why : Spec.Failure) (n : Nat) (g : Spec.Flow)
      (walk : P.Walk asked f.owner (blockTime j) φ (P.flow (ctx j f) (Abi.input P.spec f.data) φ) ((P.foreign vs).take n) g)
      (fails : g.Fails why ∨ g.Deserts (fun t => (Talk.last j vs).ledger.code (Fin.ofNat _ t) = []) why) (exit : a.exit = Abi.exit P.spec why)
      (back : a.pending = j) (paid : why ≠ .invalid → f.gas ≤ a.gasLeft + P.claim f.data + ((P.foreign vs).map Talk.used).sum) :
      Acts P asked j f φ vs a φ
  | done (r : Spec.Outcome)
      (walk : P.Walk asked f.owner (blockTime j) φ (P.flow (ctx j f) (Abi.input P.spec f.data) φ) (P.foreign vs) (.done r))
      (exit : a.exit = .returned
        (Abi.encode (Abi.outputs P.spec (Abi.input P.spec f.data)) r.values))
      (threads : Threads f.owner j (P.foreign vs) (r.logs.map (Abi.log P.spec f.owner.val)) a.pending)
      (transient : a.pending.ledger.state.transient f.owner = j.ledger.state.transient f.owner)
      (code : a.pending.ledger.code f.owner = j.ledger.code f.owner)
      (paid : f.gas ≤ a.gasLeft + P.claim f.data + ((P.foreign vs).map Talk.used).sum) :
      Acts P asked j f φ vs a (φ.put r.state)

/-- What the report prints: a call uses at most its bound and what the contracts used that it called, however much gas it
got and however it ends. There are two exceptions. The machine stops a static call of a method that writes, and takes all.
And where the source says `invalid`, all gas is gone too. -/
theorem Package.Acts.spent {P : Package} [Hash] {asked : List Bytes} {j : State} {f : Frame} {φ ψ : Phase} {vs : List Talk}
    {a : Outcome} (h : P.Acts asked j f φ vs a ψ)
    (may : f.readOnly = false ∨ writes P.spec (Abi.input P.spec f.data) = false) :
    f.gas ≤ a.gasLeft + P.claim f.data + ((P.foreign vs).map Talk.used).sum ∨
      ∃ n g, P.Walk asked f.owner (blockTime j) φ (P.flow (ctx j f) (Abi.input P.spec f.data) φ) ((P.foreign vs).take n) g ∧
        (g.Fails .invalid ∨ g.Deserts (fun t => (Talk.last j vs).ledger.code (Fin.ofNat _ t) = []) .invalid) := by
  cases h with
  | short low => exact .inl (by omega)
  | static ro writes => rcases may with no | no <;> simp_all
  | unhelped _ _ _ _ paid | done _ _ _ _ _ _ paid => exact .inl paid
  | failed why n g walk fails _ _ paid =>
    by_cases all : why = .invalid
    · exact .inr ⟨n,g,walk,all ▸ fails⟩
    · exact .inl (paid all)

/-- What the contract relies on during a call, and what it gives to others. -/
def Package.rules (P : Package) [Hash] (asked : List Bytes) (me : Address) : Rules where
  Inv x := P.Ticks x.time ∧ ∃ φ, P.At asked x φ
  Rel x y := y.transient = x.transient ∧ y.time = x.time ∧ y.code = x.code ∧ ∀ φ, P.At asked x φ →
    ∃ ψ, P.At asked y ψ ∧ P.Later me x.time φ ψ ∧ (φ = .busy none → y.storage = x.storage ∧ (P.spec.owes ≠ none → x.balance ≤ y.balance))
  Meets j f a := (∃ φ, P.At asked (prior me j f) φ) ∧ ∀ φ, P.At asked (prior me j f) φ →
    ∃ ψ, P.Acts asked j f φ (talks (f.gas+1) (start j f)) a ψ ∧ P.At asked (account me a.pending) ψ

/-- One entry of an own frame, for every hash and every phase. -/
structure Package.Entry (P : Package) [H : Hash] (asked : List Bytes) (me : Address) (j : State)
    (f : Frame) (φ : Phase) : Prop where
  own : Own me f
  /-- The account has what the frame was paid. -/
  funds : f.value ≤ j.ledger.balance me
  native : precompile me = false
  sane : Sane j f
  tick : P.Ticks (blockTime j)
  at_ : P.At asked (prior me j f) φ
  known : ∀ b ∈ (factoryGame j f).asked H, b ∈ asked
  safe : ¬ Collides H P.layout.risk asked
  /-- Every call keeps the account within the rules, whoever is called. -/
  rely : Rely me asked (P.rules asked me) f.gas

/-- The frame never ends because a contract it calls leaves the supported
    machine. The call is the next request of the specification. -/
def Package.Waits (P : Package) [Hash] (asked : List Bytes) (me : Address) (j : State) (f : Frame)
    (φ : Phase) : Prop :=
  ∃ q w k p, stalled (f.gas+1) (start j f) = some p ∧ (Talk.mk p .refused).asks = Abi.sent q ∧
    P.Walk asked me (blockTime j) φ (P.flow (ctx j f) (Abi.input P.spec f.data) φ) (talks (f.gas+1) (start j f))
      (.call q w k)

/-- The certificate of the runtime, proved from its bytes. -/
structure Package.Frames (P : Package) : Prop where
  acts : ∀ [Hash] {asked me j f φ a}, P.Entry asked me j f φ → LocalCreate.run j f = some a →
    ∃ ψ, P.Acts asked j f φ (talks (f.gas+1) (start j f)) a ψ ∧ P.At asked (account me a.pending) ψ
  /-- Also the calls of a frame that fails in the end are made in a phase. -/
  calls : ∀ [Hash] {asked me j f φ a}, P.Entry asked me j f φ → LocalCreate.run j f = some a →
    Fed f.gas (P.claim f.data) P.spec.caps (talks (f.gas+1) (start j f)) ∧
    ∀ v ∈ talks (f.gas+1) (start j f), ∀ t b, v.result = .called t b →
      Routed me t.entry t.child ∧ ∃ χ, P.At asked (prior me t.entry t.child) χ
  /-- The frame always finishes, unless a contract it has to call does not. -/
  total : ∀ [Hash] {asked me j f φ}, P.Entry asked me j f φ → LocalCreate.run j f = none →
    P.Waits asked me j f φ

/-! ### Closure over all call trees -/

section
variable {P : Package} {me : Address} {now : Nat}

theorem Package.Moves.trans {d : Doors} {s t u : Spec.State} :
    P.Moves me now d s t → P.Moves me now d t u → P.Moves me now d s u
  | .refl _ _, h => h
  | .step c i real ether flow rest, h => .step c i real ether flow (rest.trans h)

theorem Package.Later.refl : ∀ φ, P.Later me now φ φ
  | .idle _ => .idle (.refl _ _)
  | .busy none => .shut
  | .busy (some _) => .window (.refl _ _)

theorem Package.Later.trans {φ ψ χ : Phase} (a : P.Later me now φ ψ) (b : P.Later me now ψ χ) :
    P.Later me now φ χ := by
  cases a with
  | idle m => cases b with | idle n => exact .idle (m.trans n)
  | shut => exact b
  | window m => cases b with | window n => exact .window (m.trans n)

variable [H : Hash] {asked : List Bytes} {j entry : State} {f : Frame} {a : Outcome} {φ ψ : Phase}
  {p : Process}

theorem Package.Walk.runs {g h : Spec.Flow} {vs : List Talk} {r : Spec.Outcome}
    (walk : P.Walk asked me now φ g vs h) (rest : P.Runs me now h r) : P.Runs me now g r := by
  induction walk with
  | nil => exact rest
  | skip _ _ ih => exact ih rest
  | shut s _ _ _ ih => exact .shut s _ (ih rest)
  | window _ _ _ moves _ _ _ ih => exact .window moves _ (ih rest)

theorem Package.Walk.failed {g h : Spec.Flow} {vs : List Talk} (walk : P.Walk asked me now φ g vs h)
    {why : Spec.Failure} (e : g = .fail why) : h = .fail why := by
  induction walk with
  | nil => exact e
  | skip _ _ ih => exact ih e
  | shut | window => cases e

/-- What a flow shows after some calls, it shows. -/
theorem Package.Walk.shown {g h : Spec.Flow} {vs : List Talk} {t : Spec.State}
    (walk : P.Walk asked me now φ g vs h) (rest : P.AtCall me now h t) : P.AtCall me now g t := by
  induction walk with
  | nil => exact rest
  | skip _ _ ih => exact ih rest
  | shut s _ _ _ ih => exact .shut s _ (ih rest)
  | window _ _ _ moves _ _ _ ih => exact .window moves _ (ih rest)

theorem Package.Walk.skips (g : Spec.Flow) : ∀ vs : List Talk, (∀ v ∈ vs, v.Idle) →
    P.Walk asked me now φ g vs g
  | [], _ => .nil g
  | v :: vs, h => .skip (h v List.mem_cons_self)
    (skips g vs fun u m => h u (List.mem_cons_of_mem _ m))

/-- The matching agrees with `Flow.after`, the meaning of a flow in the
    specification language. -/
theorem Package.Walk.after {g h : Spec.Flow} {vs : List Talk} (walk : P.Walk asked me now φ g vs h) :
    ∃ xs, g.after xs = some h := by
  induction walk with
  | nil g => exact ⟨[],by cases g <;> rfl⟩
  | skip _ _ ih => exact ih
  | @shut q k v _ _ s _ _ _ ih =>
    obtain ⟨xs,e⟩ := ih
    exact ⟨⟨q,v.reply q,s⟩ :: xs,by rw [Spec.Flow.after,ite_eq_left rfl]; exact e⟩
  | @window q w k v _ _ s _ _ _ _ _ _ _ ih =>
    obtain ⟨xs,e⟩ := ih
    exact ⟨⟨q,v.reply q,s⟩ :: xs,by rw [Spec.Flow.after,ite_eq_left rfl]; exact e⟩

omit H in
/-- What a frame sees of its call is what a call can look like. -/
theorem genuine (own : f.owner = me) (funds : f.value ≤ j.ledger.balance me) (sane : Sane j f) :
    Genuine me (blockTime j) (ctx j f) := by
  subst own
  exact ⟨rfl,f.sender.isLt,sane.value,Nat.lt_of_le_of_lt (le_supply _ _) sane.ether,rfl,j.ledger.state.timestamp.isLt,funds⟩

/-- What one frame does to the contract is a step of the specification. -/
theorem Package.Acts.later {vs : List Talk} (h : P.Acts asked j f φ vs a ψ) (own : f.owner = me)
    (funds : f.value ≤ j.ledger.balance me) (sane : Sane j f)
    (ether : ∀ s, φ.state? = some s → P.spec.Backs s (j.ledger.balance me - f.value)) :
    P.Later me (blockTime j) φ ψ ∧ (φ = .busy none → a.pending = j) ∧
      a.pending.ledger.state.transient me = j.ledger.state.transient me ∧ a.pending.ledger.code me = j.ledger.code me := by
  subst own
  cases h with
  | short _ _ back | unhelped _ _ _ back => exact ⟨.refl _,fun _ => back,by rw [back],by rw [back]⟩
  | static _ _ _ back => exact ⟨.refl _,fun _ => back,by rw [back],by rw [back]⟩
  | failed _ _ _ _ _ _ back => exact ⟨.refl _,fun _ => back,by rw [back],by rw [back]⟩
  | done r walk _ _ transient code =>
    have real : Genuine f.owner (blockTime j) (ctx j f) := ⟨rfl,f.sender.isLt,sane.value,
      Nat.lt_of_le_of_lt (le_supply _ _) sane.ether,rfl,j.ledger.state.timestamp.isLt,funds⟩
    have runs := walk.runs (.done r)
    match φ with
    | .idle s => exact ⟨.idle (.step _ _ real (ether s rfl) runs (.refl _ _)),nofun,transient,code⟩
    | .busy none => exact absurd (walk.failed rfl) nofun
    | .busy (some w) => exact ⟨.window (.step _ _ real (ether _ rfl) runs (.refl _ _)),nofun,transient,code⟩

/-- An own frame finds the ether that the source promises, without what it was paid. -/
theorem prior_covered (own : f.owner = me) (h : P.At asked (prior me j f) φ) (s : Spec.State) (e : φ.state? = some s) :
    P.spec.Backs s (j.ledger.balance me - f.value) := by
  have := h.covered s e
  rwa [prior_own own] at this

omit H in
private theorem at_credit [Hash] {x : Account} (h : P.At asked x φ) (v : Nat) :
    P.At asked (x.credit v) φ := ⟨h.code,h.fixed,h.words,h.brief,h.quiet,h.keyed,h.phase,fun s e => (h.covered s e).more (Nat.le_add_right _ v)⟩

theorem children_talks {n : Nat} (low : p.env.gas < n) (done : eval entry p = some a) :
    ∀ t ∈ children entry n p, ∃ v ∈ talks n p, ∃ b, v.result = .called t b := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    rw [children]
    cases act : step p with
    | unsupported => exact fun _ m => absurd m List.not_mem_nil
    | halt => exact fun _ m => absurd m List.not_mem_nil
    | next q =>
      have := next_lt act
      rw [eval_next act] at done
      intro t m
      obtain ⟨v,mem,b,e⟩ := ih (by omega) done t m
      refine ⟨v,?_,b,e⟩
      rw [talks,step_known (by rw [act]; nofun),act]
      dsimp only
      split
      · exact List.mem_cons_of_mem _ mem
      split
      · exact List.mem_cons_of_mem _ mem
      · exact List.mem_cons_of_mem _ mem
      · exact mem
    | enter t =>
      have came := entered_step act
      rw [eval_enter came] at done
      rw [talks,step_known (by rw [act]; nofun),act]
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

/-- In a frame without observations nobody else ran. -/
theorem talks_quiet {n : Nat} (low : p.env.gas < n) (done : eval entry p = some a)
    (quiet : a.observed = []) : ∀ v ∈ talks n p, v.Idle := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    have known : step p ≠ .unsupported := fun e => by rw [eval,drive,e] at done; contradiction
    rw [talks,step_known known]
    cases act : step p with
    | unsupported => exact fun _ m => absurd m List.not_mem_nil
    | halt => exact fun _ m => absurd m List.not_mem_nil
    | next q =>
      have := next_lt act
      rw [eval_next act] at done
      dsimp only
      rw [ite_eq_right (fun c => known (step_create c))]
      split
      · intro v m
        rcases List.mem_cons.mp m with rfl | m
        · exact .inl rfl
        · exact ih (by omega) done v m
      · intro v m
        rcases List.mem_cons.mp m with rfl | m
        · exact .inr ⟨_,_,rfl⟩
        · exact ih (by omega) done v m
      · exact ih (by omega) done
    | enter t =>
      have none_ := children_quiet low done quiet
      rw [children,act] at none_
      cases none_

/-- No code can change the block time. -/
theorem drive_time {n : Nat} (done : LocalCreate.drive entry n p = some a) (same : blockTime entry = blockTime p.journal) :
    blockTime a.pending = blockTime p.journal := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [LocalCreate.drive] at done
    cases act : LocalCreate.step p <;> rw [act] at done <;> dsimp only at done
    case unsupported => contradiction
    case halt e left =>
      cases done
      unfold close
      dsimp only
      split
      · rfl
      · exact same
    case next q =>
      have t := top_time act
      exact (ih done (same.trans t.symm)).trans t
    case enter t =>
      have ⟨e,u⟩ := enter_time (top_enter act)
      cases ran : run t.entry t.child <;> rw [ran] at done
      · contradiction
      next b =>
        have r := resume_time (a := b) (top_enter act) (ran_time ran)
        exact (ih done (same.trans r.symm)).trans r

theorem run_time (ran : LocalCreate.run j f = some a) : blockTime a.pending = blockTime j := by
  unfold LocalCreate.run at ran
  split at ran
  · contradiction
  · exact drive_time ran rfl

theorem talks_time {n : Nat} : ∀ v ∈ talks n p, blockTime v.after = blockTime p.journal ∧
    ∀ t b, v.result = .called t b → blockTime t.entry = blockTime p.journal := by
  induction n generalizing p with
  | zero => exact fun _ m => absurd m List.not_mem_nil
  | succ n ih =>
    rw [talks]
    cases act : LocalCreate.step p <;> dsimp only
    case halt => exact fun _ m => absurd m List.not_mem_nil
    case unsupported => exact fun _ m => absurd m List.not_mem_nil
    case next q =>
      have t := top_time act
      have tail : ∀ v ∈ talks n q, blockTime v.after = blockTime p.journal ∧
          ∀ t b, v.result = .called t b → blockTime t.entry = blockTime p.journal := by rw [← t]; exact ih
      split
      · exact List.forall_mem_cons.mpr ⟨⟨t,nofun⟩,tail⟩
      split
      · exact List.forall_mem_cons.mpr ⟨⟨rfl,nofun⟩,tail⟩
      · next begins =>
        refine List.forall_mem_cons.mpr ⟨⟨?_,nofun⟩,tail⟩
        change blockTime (finishCall _ _).journal = _
        rw [(answered begins).journal]; rfl
      · exact tail
    case enter t =>
      cases ran : run t.entry t.child <;> dsimp only
      · exact fun _ m => absurd m List.not_mem_nil
      next b =>
        have r := resume_time (a := b) (top_enter act) (ran_time ran)
        refine List.forall_mem_cons.mpr ⟨⟨r,fun u c e => ?_⟩,by rw [← r]; exact ih⟩
        cases e
        exact (enter_time (top_enter act)).1

/-- What is known about every call of a frame. -/
theorem talks_known {n : Nat} (fit : Fit p) (known : ∀ b ∈ (followCreate entry n p).asked H, b ∈ asked) :
    ∀ v ∈ talks n p, ∀ t b, v.result = .called t b → Sane t.entry t.child ∧
      run t.entry t.child = some b ∧ ∀ x ∈ hashed t.entry (start t.entry t.child), x ∈ asked := by
  induction n generalizing p with
  | zero => exact fun _ m => absurd m List.not_mem_nil
  | succ n ih =>
    rw [followCreate,Game.asked_bind,moveCreate_eval] at known
    rw [talks]
    cases act : LocalCreate.step p <;> rw [act] at known <;> dsimp only at known ⊢
    case halt => exact fun _ m => absurd m List.not_mem_nil
    case unsupported => exact fun _ m => absurd m List.not_mem_nil
    case next q =>
      have tail := ih (top_fit fit act) fun b m => known b (List.mem_append_right _ m)
      split
      · exact List.forall_mem_cons.mpr ⟨nofun,tail⟩
      split
      · exact List.forall_mem_cons.mpr ⟨nofun,tail⟩
      · exact List.forall_mem_cons.mpr ⟨nofun,tail⟩
      · exact tail
    case enter t =>
      have go := top_enter act
      rw [Game.asked_bind,runGame_eval] at known
      cases ran : run t.entry t.child <;> rw [ran] at known
      · exact fun _ m => absurd m List.not_mem_nil
      next b =>
        refine List.forall_mem_cons.mpr ⟨fun u c e => ?_,ih (fit.resume go ran) fun b m =>
          known b (List.mem_append_right _ (List.mem_append_right _ m))⟩
        cases e
        refine ⟨fit.enter go,ran,fun x m => known x (List.mem_append_right _ (List.mem_append_left _ ?_))⟩
        rw [runGame_asked H (run_native ran)]; exact m

/-- The outer frame of a transaction to another contract. -/
theorem top_walk {R : Rules} (D : Disciplined me asked R) (solid : ∀ x, R.Inv x → x.code ≠ [])
    {n : Nat} (fit : Fit p) (foreign : p.env.owner ≠ me)
    (first : R.Inv (account me entry)) (inv : R.Inv (account me p.journal))
    (rel : R.Rel (account me entry) (account me p.journal))
    (known : ∀ b ∈ (followCreate entry n p).asked H, b ∈ asked) :
    (∀ v ∈ talks n p, ∀ t b, v.result = .called t b → Routed me t.entry t.child ∧ R.Inv (prior me t.entry t.child) ∧
      R.Rel (account me entry) (prior me t.entry t.child)) ∧
    ∀ a, LocalCreate.drive entry n p = some a →
      R.Inv (account me a.pending) ∧ R.Rel (account me entry) (account me a.pending) := by
  induction n generalizing p with
  | zero => exact ⟨fun _ m => absurd m List.not_mem_nil,nofun⟩
  | succ n ih =>
    have facts := talks_known fit known
    rw [followCreate,Game.asked_bind,moveCreate_eval] at known
    rw [talks] at facts ⊢
    rw [LocalCreate.drive]
    cases act : LocalCreate.step p <;> rw [act] at known facts <;> dsimp only at known facts ⊢
    case unsupported => exact ⟨fun _ m => absurd m List.not_mem_nil,nofun⟩
    case halt e left =>
      refine ⟨fun _ m => absurd m List.not_mem_nil,fun a e => ?_⟩
      cases e
      unfold close
      dsimp only
      split
      · exact ⟨inv,rel⟩
      · exact ⟨first,D.refl _⟩
    case next q =>
      obtain ⟨same,owner⟩ := top_foreign foreign (solid _ inv) act
      have ⟨head,rest⟩ := ih (top_fit fit act) (owner ▸ foreign) (same ▸ inv) (same ▸ rel)
        fun b m => known b (List.mem_append_right _ m)
      refine ⟨?_,rest⟩
      split
      · exact List.forall_mem_cons.mpr ⟨nofun,head⟩
      split
      · exact List.forall_mem_cons.mpr ⟨nofun,head⟩
      · exact List.forall_mem_cons.mpr ⟨nofun,head⟩
      · exact head
    case enter t =>
      have go := top_enter act
      obtain ⟨routed,owner,same,_⟩ := foreign_enter foreign go
      have paid := enter_prior foreign go
      rw [Game.asked_bind,runGame_eval] at known
      cases ran : run t.entry t.child <;> rw [ran] at known facts
      · exact ⟨fun _ m => absurd m List.not_mem_nil,nofun⟩
      next b =>
        have ⟨sane,_,mine⟩ := facts _ List.mem_cons_self t b rfl
        have kept := D.call routed sane (paid ▸ inv) mine ran
        have after : R.Inv (account me (resume t b).journal) ∧
            R.Rel (account me entry) (account me (resume t b).journal) := by
          rw [account_resume]
          split
          · exact ⟨kept.inv,D.trans rel (paid ▸ kept.rel)⟩
          · rw [same]; exact ⟨inv,rel⟩
        have ⟨head,rest⟩ := ih (fit.resume go ran)
          (show t.suspended.env.owner ≠ me from owner ▸ foreign) after.1 after.2
          fun b m => known b (List.mem_append_right _ (List.mem_append_right _ m))
        refine ⟨List.forall_mem_cons.mpr ⟨fun u c e => ?_,head⟩,rest⟩
        cases e
        exact ⟨routed,paid ▸ inv,paid ▸ rel⟩

/-- One entry into the code settles every call tree in every world. -/
theorem Package.Frames.disciplined (cert : P.Frames) (native : precompile me = false)
    (safe : ¬ Collides H P.layout.risk asked) : Disciplined me asked (P.rules asked me) where
  refl x := ⟨rfl,rfl,rfl,fun φ h => ⟨φ,h,.refl φ,fun _ => ⟨rfl,fun _ => Nat.le_refl _⟩⟩⟩
  trans := fun ⟨e,t,c,one⟩ ⟨g,u,d,two⟩ => ⟨g.trans e,u.trans t,d.trans c,fun φ h => by
    obtain ⟨ψ,hψ,a,x⟩ := one φ h
    obtain ⟨χ,hχ,b,y⟩ := two ψ hψ
    refine ⟨χ,hχ,a.trans (t ▸ b),fun z => ?_⟩
    subst z
    cases a
    exact ⟨(y rfl).1.trans (x rfl).1,fun o => Nat.le_trans ((x rfl).2 o) ((y rfl).2 o)⟩⟩
  credit := fun v ⟨tick,φ,h⟩ => ⟨⟨tick,φ,at_credit h v⟩,rfl,rfl,rfl,fun ψ k => ⟨ψ,at_credit k v,.refl ψ,fun _ => ⟨rfl,fun _ => Nat.le_add_right _ v⟩⟩⟩
  frame := by
    intro j f a own funds sane ⟨tick,φ₀,h₀⟩ known ran rely
    have ⟨top,same⟩ := run_agrees ran
    have time := run_time top
    have entry (φ : Phase) (h : P.At asked (prior me j f) φ) : P.Entry asked me j f φ :=
      ⟨own,funds,native,sane,tick,h,by rw [same]; exact known,safe,rely⟩
    have each (φ : Phase) (h : P.At asked (prior me j f) φ) := cert.acts (entry φ h) top
    have ether {φ : Phase} (h : P.At asked (prior me j f) φ) := prior_covered own.1 h
    obtain ⟨ψ₀,acts₀,after₀⟩ := each φ₀ h₀
    refine ⟨⟨⟨φ₀,h₀⟩,each⟩,fun t m => ?_,⟨by rw [show (account me a.pending).time = _ from time]; exact tick,
      ψ₀,after₀⟩,(acts₀.later own.1 funds sane (ether h₀)).2.2.1,time,(acts₀.later own.1 funds sane (ether h₀)).2.2.2,fun φ h => ?_⟩
    · obtain ⟨v,mem,b,e⟩ := children_talks (Nat.lt_succ_self _) (run_eval ran) t m
      have ⟨routed,phase⟩ := (cert.calls (entry φ₀ h₀) top).2 v mem t b e
      exact ⟨routed,by rw [show (prior me t.entry t.child).time = _ from (talks_time v mem).2 t b e]; exact tick,phase⟩
    · obtain ⟨ψ,acts,after⟩ := each φ h
      have ⟨later,same,_⟩ := acts.later own.1 funds sane (ether h)
      exact ⟨ψ,after,later,fun e => by rw [same e]; exact ⟨rfl,fun _ => Nat.sub_le _ _⟩⟩

theorem stalled_none {n : Nat} (h : (stalled n p).isSome) : LocalCreate.drive entry n p = none := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [stalled] at h
    rw [LocalCreate.drive]
    cases act : LocalCreate.step p <;> rw [act] at h <;> dsimp only at h ⊢
    case next => exact ih h
    case halt => cases h
    case enter t =>
      cases ran : run t.entry t.child <;> rw [ran] at h
      · rfl
      · exact ih h

omit H in
/-- The same proved about the ordinary machine is enough, for a contract that
    creates nothing. -/
theorem Package.Frames.of_run
    (acts : ∀ [Hash] {asked me j f φ a}, P.Entry asked me j f φ → run j f = some a →
      ∃ ψ, P.Acts asked j f φ (talks (f.gas+1) (start j f)) a ψ ∧ P.At asked (account me a.pending) ψ)
    (calls : ∀ [Hash] {asked me j f φ a}, P.Entry asked me j f φ → run j f = some a →
      Fed f.gas (P.claim f.data) P.spec.caps (talks (f.gas+1) (start j f)) ∧
      ∀ v ∈ talks (f.gas+1) (start j f), ∀ t b, v.result = .called t b →
        Routed me t.entry t.child ∧ ∃ χ, P.At asked (prior me t.entry t.child) χ)
    (total : ∀ [Hash] {asked me j f φ}, P.Entry asked me j f φ → run j f = none →
      P.Waits asked me j f φ) : P.Frames := by
  have back {H : Hash} {asked me j f φ a} (e : P.Entry asked me j f φ)
      (ran : LocalCreate.run j f = some a) : run j f = some a := by
    cases low : run j f with
    | some b => rw [(run_agrees low).1] at ran; exact ran
    | none =>
      obtain ⟨_,_,_,_,stop,_⟩ := total e low
      have native : precompile f.codeAt = false := by rw [e.own.2]; exact e.native
      rw [LocalCreate.run,ite_eq_right (by simp [native]),stalled_none (by rw [stop]; rfl)] at ran
      contradiction
  exact ⟨fun e ran => acts e (back e ran),fun e ran => calls e (back e ran),fun e ran => total e (by
    cases low : run _ _ with
    | none => rfl
    | some b => rw [(run_agrees low).1] at ran; contradiction)⟩

end
end Hence.Core
