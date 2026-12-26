import Hence.Core.Sound.Guest
import Hence.Core.Sound.Relay

/-! What the caller of a contract sees, if the code of the running version lies at another address.

It is what the specification of that version says. The call costs more, by the
price of handing it over, and the running version gets all but one 64th of the
gas. So there are two more reasons to fail, and both are named here. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

/-- The calls of a version with the bound `claim`, for an input of `len` bytes. The call itself costs at most 2600. -/
def passNeed (T : Toll) (len claim : Nat) : Nat := T.before.den len + 2600 + claim + claim/63 + 1

/-- What the answer of `len` bytes needs on top, because the caller keeps only one 64th. -/
def lateNeed (T : Toll) (len answer : Nat) : Nat := T.before.den len + 2600 + 64*T.after.den answer

/-- Enough gas for a call of `m` with exactly its arguments, if the code of `P` lies at another address. The report of an
    upgrade states this number for every method, since `P.claim` is only enough for a contract with this code. See `Package.Passes.enough`. -/
def Package.passed (P : Package) (T : Toll) (m : Spec.Method) : Nat :=
  max (passNeed T (4 + Abi.size m.inputs) ((P.gas.lookup m.canonical).getD 0)) (lateNeed T (4 + Abi.size m.inputs) (Abi.size m.outputs))

/-- The same for a call without data. There is no answer. See `Package.Passes.enough_bare`. -/
def Package.passedBare (P : Package) (T : Toll) : Nat := max (passNeed T 0 P.bare) (lateNeed T 0 0)

/-- The same for a selector alone that no method has. The answer is an empty revert. See `Package.Passes.refused`. -/
def Package.passedIdle (P : Package) (T : Toll) : Nat := max (passNeed T 4 P.idle) (lateNeed T 4 0)

/-- The specified answer to a call. -/
def Package.Says (P : Package) (j : State) (f : Frame) (s : Spec.State) (D : Bytes) : Prop :=
  let i := Abi.input P.spec f.data
  (∃ r, (P.spec.enter s (ctx j f) i).Permits [] (.success r) ∧ D = Abi.encode (Abi.outputs P.spec i) r.values) ∨
    ∃ why, (P.spec.enter s (ctx j f) i).Permits [] (.failure why) ∧ D = Abi.failure P.spec why

/-- The only outcomes of such a call in the state `s`, and the state after it. -/
inductive Package.Passes (P : Package) (T : Toll) [Hash] (asked : List Bytes) (j : State) (f : Frame) (s : Spec.State) (a : Outcome) :
    Spec.State → Prop where
  | short (low : f.gas < passNeed T f.data.length (P.claim f.data)) (fail : a.exit.success = false) (back : a.pending = j) :
      Passes P T asked j f s a s
  | late (D : Bytes) (says : P.Says j f s D) (low : f.gas < lateNeed T f.data.length D.length)
      (fail : a.exit.success = false) (back : a.pending = j) : Passes P T asked j f s a s
  /-- More than 1024 calls would be open. -/
  | deep (full : 1024 ≤ j.depth) (fail : a.exit.success = false) (back : a.pending = j) : Passes P T asked j f s a s
  | static (ro : f.readOnly = true) (writes : writes P.spec (Abi.input P.spec f.data) = true)
      (fail : a.exit.success = false) (back : a.pending = j) : Passes P T asked j f s a s
  | failed (why : Spec.Failure) (flow : (P.spec.enter s (ctx j f) (Abi.input P.spec f.data)).Permits [] (.failure why))
      (exit : a.exit = .reverted (Abi.failure P.spec why)) (back : a.pending = j) : Passes P T asked j f s a s
  | done (r : Spec.Outcome) (flow : (P.spec.enter s (ctx j f) (Abi.input P.spec f.data)).Permits [] (.success r))
      (exit : a.exit = .returned (Abi.encode (Abi.outputs P.spec (Abi.input P.spec f.data)) r.values))
      (logs : a.pending.ledger.state.logs = j.ledger.state.logs ++ r.logs.map (Abi.log P.spec f.owner.val))
      (stands : ∀ left, P.Stands asked f.owner j s left → P.Stands asked f.owner a.pending r.state left) (kept : Kept f.owner j a.pending) : Passes P T asked j f s a r.state

namespace Sound
variable [H : Hash] {P : Package} {R V : Bytes} {me x : Address} {j K : State} {f : Frame} {a b : Outcome} {s t : Spec.State}
  {asked : List Bytes}

/-- The statement about one call does not depend on the code of the account. -/
theorem meets_real (own : f.owner = me) (code : j.ledger.code me = R) (after : a.pending.ledger.code me = R)
    (h : P.Meets asked (install me V j) f s {a with pending := install me V a.pending} t) : P.Meets asked j f s a t := by
  subst own
  have back {k : State} (h : install f.owner V a.pending = install f.owner V k) (c : k.ledger.code f.owner = R) :
      a.pending = k := by
    rw [← install_back (V := V) after,h,install_back c]
  have whole {e : Exit} {g : Nat} {os : List Observation}
      (h : ({a with pending := install f.owner V a.pending} : Outcome) = ⟨install f.owner V j,e,g,os⟩) : a = ⟨j,e,g,os⟩ := by
    obtain ⟨_,_,_,_⟩ := a
    simp only [Attempt.mk.injEq] at h ⊢
    exact ⟨back h.1 code,h.2⟩
  cases h with
  | short low out => exact .short low (whole out)
  | static ro writes out => exact .static ro writes (whole out)
  | failed why flow exit back_ seen paid => exact .failed why flow exit (back back_ code) seen paid
  | done r flow exit logs stands kept seen paid =>
    refine .done r flow exit logs stands ⟨?_,kept.balance,kept.nonce,kept.time,kept.others,kept.transient⟩ seen paid
    funext y
    have := congrFun kept.code y
    by_cases e : y = f.owner
    · rw [e]; exact after.trans code.symm
    · have := congrFun kept.code y
      simpa only [install,ite_eq_right e] using this

/-- What the running version answers is what the caller gets. -/
theorem passes {T : Toll} (own : f.owner = me)
    (ledger : K.ledger = j.ledger) {G : Nat}
    (answer : P.Meets asked (lentWorld K x) {relayed f x f.data G with codeAt := me} s b t)
    (paid : f.gas ≤ G + T.before.den f.data.length + 2600)
    (ends : (a.exit = passed b.exit.success (returned K x b) (World.Calls.data b.exit) ∧
        a.pending = if a.exit.success then returned K x b else j) ∨
      (G/64 + b.gasLeft < T.after.den (World.Calls.data b.exit).length ∧ a.exit = .exception ∧ a.pending = j)) :
    (P.Passes T asked j f s a s ∧ a.pending = j) ∨
      P.Passes T asked j f s a t ∧ a.pending = returned K x b ∧ b.exit.success = true := by
  subst own
  have same : (lentWorld K x).ledger = j.ledger := ledger
  have context : ctx (lentWorld K x) {relayed f x f.data G with codeAt := f.owner} = ctx j f := by
    unfold ctx
    rw [same]; rfl
  have lost (h : b.exit.success = false) (none_ : World.Calls.data b.exit = []) : a.exit.success = false ∧ a.pending = j := by
    rcases ends with ⟨e,k⟩ | ⟨_,e,k⟩
    · rw [h] at e
      have : a.exit.success = false := by rw [e]; rfl
      rw [this] at k
      exact ⟨this,k⟩
    · exact ⟨by rw [e]; rfl,k⟩
  have far {D : Bytes} (says : P.Says j f s D) (e : World.Calls.data b.exit = D)
      (low : G/64 + b.gasLeft < T.after.den (World.Calls.data b.exit).length) (exit : a.exit = .exception)
      (back : a.pending = j) : P.Passes T asked j f s a s := by
    refine .late D says ?_ (by rw [exit]; rfl) back
    rw [e] at low
    unfold lateNeed
    omega
  cases answer with
  | short low out =>
    have ⟨fail,back⟩ := lost (by rw [out]; rfl) (by rw [out]; rfl)
    refine .inl ⟨.short ?_ fail back,back⟩
    have low : G - G/64 < P.claim f.data := low
    unfold passNeed
    omega
  | static ro writes out =>
    have ⟨fail,back⟩ := lost (by rw [out]; rfl) (by rw [out]; rfl)
    exact .inl ⟨.static ro writes fail back,back⟩
  | failed why flow exit _ _ _ =>
    rw [context] at flow
    rcases ends with ⟨e,k⟩ | ⟨low,e,k⟩
    · rw [exit,Abi.exit_fails] at e
      have e : a.exit = .reverted (World.Calls.data (Abi.exit P.spec why)) := e
      rw [Abi.exit_data] at e
      have back : a.pending = j := by rw [k,e]; rfl
      exact .inl ⟨.failed why flow e back,back⟩
    · exact .inl ⟨far (.inr ⟨why,flow,rfl⟩) (by rw [exit,Abi.exit_data]) low e k,k⟩
  | done r flow exit logs stands kept _ _ =>
    rw [context] at flow
    rcases ends with ⟨e,k⟩ | ⟨low,e,k⟩
    · have ok : b.exit.success = true := by rw [exit]; rfl
      rw [ok] at e
      have good : a.exit.success = true := by rw [e]; rfl
      rw [good,ite_eq_left rfl] at k
      have world : a.pending.ledger = b.pending.ledger := by rw [k]; unfold returned; rw [ok]; rfl
      refine .inr ⟨.done r flow (by rw [e,exit]; rfl) ?_ ?_ ?_,k,ok⟩
      · rw [world,logs,same]; rfl
      · unfold Package.Stands
        rw [world]
        unfold Package.Stands at stands
        rw [same] at stands; exact stands
      · obtain ⟨c,d,n,u,o,v⟩ := kept
        rw [same] at c d n u o v
        exact ⟨by rw [world]; exact c,by rw [world]; exact d,by rw [world]; exact n,by rw [world]; exact u,
          by rw [world]; exact o,by rw [world]; exact v⟩
    · exact .inl ⟨far (.inl ⟨r,flow,rfl⟩) (by rw [exit]; rfl) low e k,k⟩

end Sound
end Hence.Core
