import Hence.Core.Exec.Run
import Hence.Core.Exec.Statement
import Hence.Core.Exec.Holes
import Hence.Core.Sound.Machine

/-! From verified leaves to the statement about one entry. -/
namespace Hence.Core
open EVM World World.Execution

/-- The invariant between calls. Every stored word is a machine word. -/
structure Package.Ready (P : Package) [Hash] (asked : List EVM.Bytes) (a : Address) (j : State)
    (s : Spec.State) (left : Nat → Nat := fun _ => 0) : Prop where
  code : P.Image (j.ledger.code a)
  fixed : P.Fixed (j.ledger.code a) s
  stands : P.Stands asked a j s left
  valid : Spec.Valid P.spec s
  keyed : Spec.Keyed P.spec s
  words : ∀ k, k < modulus → j.ledger.state.current a k < modulus
  brief : ∀ k, k < modulus → j.ledger.state.transient a k < modulus
  quiet : ∀ k, P.guard ≠ some k → j.ledger.state.transient a k = 0
  tick : P.Ticks j.ledger.state.timestamp.val

/-- Facts of the machine, not restrictions of a request. -/
structure Physical (a : Address) (f : World.Frame) : Prop where
  owner : f.owner = a
  code : f.codeAt = a
  native : World.Calls.precompile a = false
  gas : f.gas < 2^64
  value : f.value < modulus
  /-- A caller pays for the memory of the calldata, and a transaction for each of its bytes. -/
  data : f.data.length < 2^64

/-- What every call can rely on. -/
theorem Physical.real {a : Address} {f : World.Frame} {j : State} (phys : Physical a f) (funds : f.value ≤ j.ledger.balance a)
    (ether : Sound.supply j.ledger.balance < modulus) : (ctx j f).Real where
  sender := f.sender.isLt
  self := f.owner.isLt
  value := phys.value
  balance := Nat.lt_of_le_of_lt (Sound.le_supply _ _) ether
  time := j.ledger.state.timestamp.isLt
  funds := by change _ ≤ j.ledger.balance f.owner; rw [phys.owner]; exact funds

namespace Exec

/-- What remains to be shown about one leaf. `σ` ranges over all calls, all
reachable states and all hashes without a collision in the history. -/
def Leaf.Fulfills (P : Package) [Hash] (l : Leaf) (σ : Val) (s : Spec.State) : Prop :=
  let i := Abi.input P.spec σ.frame.data
  let flow := P.spec.enter s (ctx σ.base σ.frame) i
  match l.kind with
  | .fault => (σ.frame.readOnly = true ∧ writes P.spec i = true) ∨ flow.Fails .invalid
  | .reverted => ∃ why, flow.Fails why ∧ .reverted (l.data.den σ) = Abi.exit P.spec why
  | .returned => ∃ r, flow = .done r ∧
      l.data.den σ = Abi.encode (Abi.outputs P.spec i) r.values ∧
      l.state.logs.reverse.map (SLog.den σ) = r.logs.map (Abi.log P.spec σ.frame.owner.val) ∧
      Storage.Represents P.layout σ.asked (l.state.writes.over σ (σ.store 0)) (P.cells r.state) σ.left

/-- The storage at entry represents the tables `s`, which may be invalid. -/
structure Leaf.Placed (P : Package) [H : Hash] (l : Leaf) (σ : Val) (s : Spec.State) : Prop where
  wf : σ.WF
  path : l.state.holds σ
  asks : ∀ a ∈ l.state.asks, a.bytes σ ∈ σ.asked
  safe : ¬ Storage.Collides H P.layout.risk σ.asked
  stands : P.Stands σ.asked σ.frame.owner σ.base s σ.left
  tick : P.Ticks σ.base.ledger.state.timestamp.val

structure Leaf.Assumes (P : Package) [H : Hash] (l : Leaf) (σ : Val) (s : Spec.State) : Prop extends
    l.Placed P σ s where
  valid : Spec.Valid P.spec s
  keyed : Spec.Keyed P.spec s
  real : (ctx σ.base σ.frame).Real
  fixed : P.Fixed (σ.buf .code) s

theorem Leaf.Assumes.proper {P : Package} [Hash] {l : Leaf} {σ : Val} {s : Spec.State} (h : l.Assumes P σ s) :
    Spec.Proper P.spec s := ⟨h.valid,h.keyed⟩

def Leaf.Good (P : Package) (l : Leaf) : Prop :=
  ∀ [Hash] (σ : Val) (s : Spec.State), l.Assumes P σ s → l.Fulfills P σ s

/-- No call ever takes this path. -/
def Leaf.Void (l : Leaf) : Prop := ∀ [Hash] (σ : Val), σ.WF → l.state.holds σ → False

/-- Whether a word depends on the length of the code of an account. -/
def W.looks : W → Bool
  | .codeSize .. => true
  | .un _ a | .hash a | .fetch _ a | .sel _ a | .tsel _ a => a.looks
  | .bin _ a b | .cons a b => a.looks || b.looks
  | .addmod a b c | .mulmod a b c | .ite a b c => a.looks || b.looks || c.looks
  | _ => false

/-- The path knows something about the length of the code of an account. -/
def Leaf.looks (l : Leaf) : Bool := l.state.path.any fun | .test w _ => w.looks | _ => false

/-- Nothing but the leaf's writes and logs happened. -/
def Leaf.plain (l : Leaf) : Bool := l.state.epoch = 0 && l.state.outer = 0 && l.state.twrites.isEmpty

/-- A way to enter the code: facts known before the first instruction. -/
abbrev Route := List Fact

def Route.start (r : Route) : Sym := {path := r}

/-- What an initcode of `n` bytes knows before it runs: its arguments stand behind it, and both together are not longer
than EIP-3860 allows. So a copy of the arguments has a price. -/
def initRoute (n : Nat) : Route :=
  [.test (.bin .lt (.size .code) (.lit n)) false,.test (.bin .gt (.size .code) (.lit 49152)) false]

/-- The same for a new account. -/
def birthRoute (n : Nat) : Route := .blank :: initRoute n

def entryVal (asked : List EVM.Bytes) (j : State) (f : World.Frame) (left : Nat → Nat := fun _ => 0) : Val :=
  {frame := f, asked, world := fun _ => j, var := fun _ => 0, reply := fun _ => [], left}

variable [H : Hash] {P : Package} {asked : List EVM.Bytes} {a : Address} {j : State}
  {f : World.Frame} {s : Spec.State} {left : Nat → Nat}

omit H in
theorem entry_wf [H : Hash] (ready : P.Ready asked a j s left) (phys : Physical a f) (funds : f.value ≤ j.ledger.balance a)
    (ether : Sound.supply j.ledger.balance < modulus) (size : P.runtime.length < modulus) : (entryVal asked j f left).WF := by
  refine ⟨phys.gas,phys.value,by change f.value ≤ j.ledger.balance f.owner; rw [phys.owner]; exact funds,fun b => ?_,phys.data,fun _ => Nat.two_pow_pos 64,fun _ => Nat.two_pow_pos 256,fun _ k h => ?_,fun _ k h => ?_,
    fun _ => Nat.lt_of_le_of_lt (Sound.le_supply _ _) ether⟩
  · cases b with
    | data => exact Nat.lt_trans phys.data (by decide)
    | code =>
      change (j.ledger.code f.codeAt).length < modulus
      rw [phys.code,ready.code.1]; exact size
    | reply => exact Nat.two_pow_pos 256
  · change j.ledger.state.current f.owner k < _
    rw [phys.owner]; exact ready.words k h
  · change j.ledger.state.transient f.owner k < _
    rw [phys.owner]; exact ready.brief k h

omit H in
theorem initRoute_holds [H : Hash] {ρ : Val} {init tail : EVM.Bytes} (code : ρ.buf .code = init ++ tail)
    (small : (init ++ tail).length ≤ 49152) : (initRoute init.length).start.holds ρ := by
  have front : init.length ≤ (init ++ tail).length := by rw [List.length_append]; exact Nat.le_add_right _ _
  have a : init.length % modulus = init.length :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans front small) (by decide))
  have b : 49152 % modulus = 49152 := by decide
  intro f mem
  simp only [Route.start,initRoute,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> simp only [Fact.holds,W.den,Bin.eval,code,a,b]
  · exact ite_eq_right (by omega)
  · exact ite_eq_right (by omega)

theorem birthRoute_holds [H : Hash] {ρ : Val} {init tail : EVM.Bytes} (blank : ∀ k, ρ.store 0 k = 0) (code : ρ.buf .code = init ++ tail)
    (small : (init ++ tail).length ≤ 49152) : (birthRoute init.length).start.holds ρ := by
  intro f mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact blank
  · exact initRoute_holds code small f mem

omit H in
theorem entry_rep [H : Hash] (r : Route) : Rep (entryVal asked j f left) r.start (start j f) :=
  ⟨⟨rfl,rfl,rfl,Lay.of rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩,rfl,rfl,
    (List.append_nil _).symm,fun _ m => absurd m List.not_mem_nil,
    fun _ m => absurd m List.not_mem_nil,fun _ m => by cases m⟩⟩,
    Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

omit H in
theorem after_nil (g : Spec.Flow) : g.after [] = some g := by cases g <;> rfl

/-- One entry through one route. -/
theorem entry_sound (ready : P.Ready asked a j s left) (phys : Physical a f) (funds : f.value ≤ j.ledger.balance a)
    (ether : Sound.supply j.ledger.balance < modulus)
    (size : P.runtime.length < modulus) (housed : P.housed = true) {c : Code} (closed : c.outside = none) (uncut : c.cuts = []) (img : c.For (j.ledger.code a))
    (hashes : ∀ b ∈ Storage.hashed j (start j f), b ∈ asked)
    (safe : ¬ Storage.Collides H P.layout.risk asked)
    {r : Route} {n : Nat} {ls : List Leaf} (run_ : exec c n r.start = .ok ls)
    (route : ∀ x ∈ r, x.holds (entryVal asked j f left))
    (good : ∀ l ∈ ls, l.Good P) (plain : ∀ l ∈ ls, l.plain = true)
    (bound : ∀ l ∈ ls, l.Void ∨ l.state.need ≤ P.claim f.data) :
    ∃ o t, run j f = some o ∧ P.Meets asked j f s o t ∧ P.Ready asked a o.pending t left := by
  have wf := entry_wf (f := f) ready phys funds ether size
  have native : World.Calls.precompile f.codeAt = false := by rw [phys.code]; exact phys.native
  have open_ : run j f = eval j (start j f) := by
    unfold Execution.run; rw [ite_eq_right (by rw [native]; decide)]; rfl
  have image_ : Execution.image (start j f) = j.ledger.code a := by
    change j.ledger.code f.codeAt = _; rw [phys.code]
  obtain ⟨σ,ag,wf',l,mem,holds,ends⟩ := exec_sound closed uncut run_ wf route (Nat.succ_pos 0)
    (by rw [image_]; exact img) (entry_rep r) j hashes
  have frame : σ.frame = f := ag.frame
  have base : σ.base = j := ag.base
  have asks : σ.asked = asked := ag.asked
  have rests : σ.left = left := ag.left
  have shape := plain l mem
  simp only [Leaf.plain,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at shape
  obtain ⟨⟨ep,out⟩,tw⟩ := shape
  have assume (x : ∀ b ∈ l.state.asks, b.bytes σ ∈ σ.asked) : l.Assumes P σ s :=
    ⟨⟨wf',holds,x,by rw [asks]; exact safe,
     by rw [asks,frame,base,phys.owner,rests]; exact ready.stands,by rw [base]; exact ready.tick⟩,ready.valid,ready.keyed,
     by rw [base,frame]; exact phys.real funds ether,
     by change P.Fixed (σ.base.ledger.code σ.frame.codeAt) s; rw [base,frame,phys.code]; exact ready.fixed⟩
  cases ends with
  | short o low =>
    exact ⟨_,s,open_.trans o,.short (Nat.lt_of_lt_of_le (frame ▸ low)
      ((bound l mem).resolve_left fun v => v σ wf' holds)) rfl,ready⟩
  | fault q at_ kind o =>
    have g := good l mem σ s (assume at_.links.asks)
    simp only [Leaf.Fulfills,kind,frame,base] at g
    rcases g with g | g
    · exact ⟨_,s,open_.trans o,.static g.1 g.2 rfl,ready⟩
    · exact ⟨_,s,open_.trans o,.failed .invalid ⟨0,_,after_nil _,g⟩ rfl rfl rfl fun no => absurd rfl no,ready⟩
  | done q gasLeft at_ seen kind o paid _ _ cost =>
    have g := good l mem σ s (assume at_.links.asks)
    have links := at_.links
    have cheap : f.gas ≤ gasLeft + P.claim f.data := Nat.le_trans (frame ▸ paid) (Nat.add_le_add_left
      (Nat.le_trans cost ((bound l mem).resolve_left fun v => v σ wf' holds)) _)
    cases k : l.kind with
    | fault => exact absurd k kind
    | reverted =>
      simp only [Leaf.Fulfills,k,frame,base] at g
      obtain ⟨why,flow,data⟩ := g
      rw [k] at o
      exact ⟨_,s,open_.trans o,.failed why ⟨0,_,after_nil _,flow⟩
        data rfl seen fun _ => cheap,ready⟩
    | returned =>
      simp only [Leaf.Fulfills,k,frame,base,asks,rests] at g
      obtain ⟨r,flow,data,logs,store⟩ := g
      rw [k] at o
      have cur : q.journal.ledger.state.current f.owner = l.state.writes.over σ (σ.store 0) := by
        have := links.store; rw [ep,frame] at this; exact this
      have world : σ.world l.state.outer = j := by rw [out]; exact base
      have trans_ : q.journal.ledger.state.transient f.owner = j.ledger.state.transient f.owner := by
        have := links.tstore
        rw [ep,frame,tw] at this
        rw [this]
        change (σ.world 0).ledger.state.transient σ.frame.owner = _
        rw [show σ.world 0 = j from base,frame]
      have code := links.code
      have bal := links.balance
      have non := links.nonce
      have oth := links.others
      have lg := links.logs
      have tm := links.time
      rw [base] at tm
      rw [world] at code bal non oth lg
      rw [frame] at oth
      refine ⟨_,r.state,open_.trans o,.done r ⟨_,after_nil _,flow⟩ (by rw [← data]; rfl)
        (lg.trans (by rw [logs])) ?_ ⟨code,bal,non,tm,oth,trans_⟩ seen cheap,?_⟩
      · intro l h
        change Storage.Represents _ _ (q.journal.ledger.state.current f.owner) _ _
        rw [cur]; exact store.trade (by have := ready.stands; rwa [← phys.owner] at this) h
      · have good : P.Right (j.ledger.code a) r.state := by
          have := P.right_enter housed (phys.real funds ether) ⟨⟨ready.valid,ready.keyed⟩,ready.fixed⟩ (Abi.input P.spec f.data)
          rw [flow] at this; exact this
        refine ⟨?_,?_,?_,good.1.1,good.1.2,?_,?_,fun x other => ?_,?_⟩
        · change P.Image (q.journal.ledger.code a)
          rw [code]; exact ready.code
        · change P.Fixed (q.journal.ledger.code a) r.state
          rw [code]; exact good.2
        · change Storage.Represents _ _ (q.journal.ledger.state.current a) _ _
          rw [← phys.owner,cur]; exact store
        · intro x small
          change q.journal.ledger.state.current a x < _
          rw [← phys.owner,cur]
          have : ∀ ws : Writes, ws.over σ (σ.store 0) x < modulus := by
            intro ws
            induction ws with
            | nil => exact wf'.store 0 x small
            | cons w ws ih =>
              change (if x = w.1.den σ then w.2.den σ else _) < _
              split
              · exact W.den_lt wf' _
              · exact ih
          exact this _
        · intro x small
          change q.journal.ledger.state.transient a x < _
          rw [← phys.owner,trans_,phys.owner]; exact ready.brief x small
        · change q.journal.ledger.state.transient a x = 0
          rw [← phys.owner,trans_,phys.owner]; exact ready.quiet x other
        · change P.Ticks q.journal.ledger.state.timestamp.val
          rw [tm]; exact ready.tick

end Exec
end Hence.Core
