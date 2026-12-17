import FormalEVM.IR.Auto.Batch.Realized
import FormalEVM.IR.Auto.Stitch
import FormalEVM.LP.Write

/-! Automatic verification of allowance policies from generated storage
segments. The inputs are a fragment and a policy, never a list of path PCs.
The verified continuation begins immediately after the two balance writes. -/
namespace FormalEVM.IR.Auto.Allowance
open EVM

inductive Policy where
  | metered
  | issuerOrMax

def free (policy : Policy) (issuer caller amount : Nat) : Prop :=
  match policy with
  | .metered => False
  | .issuerOrMax => caller = issuer ∨ amount = modulus - 1

instance (policy : Policy) (issuer caller amount : Nat) :
    Decidable (free policy issuer caller amount) := by
  cases policy <;> unfold free <;> infer_instance

def Paid (c : Bytes) (i : Input) (e : Storage.Env) (st : Storage.State)
    (a b n : Nat) (base : Storage.State) (slots : Nat → Nat) :=
  ∃ final : Storage.State, final.current = slots ∧ final.logs = base.logs ∧
    Finished c i e st LP.reserve false (write 32 1) (LP.logged final e "Transfer" a b n)

def Tail {c : Bytes} (r : LP.Shared c) (policy : Policy) :=
  ∀ (i : Input) (e : Storage.Env) (st t : Storage.State) (a b n : Nat),
    e.static = false → t.current (LP.limit a e.caller) < modulus →
    ReachedFrom {} c i e st 49500 ⟨r.spend,[a,b,n],[]⟩ t →
    let k := LP.limit a e.caller
    if free policy (t.current 0) e.caller (t.current k) then Paid c i e st a b n t t.current
    else if t.current k < n then Finished c i e st LP.reserve true [] st
    else Paid c i e st a b n t (LP.spent t e a n).current

theorem touched (t : Storage.State) (k : Nat) : (t.touch k).current = t.current := rfl

theorem key (a b : Nat) :
    (((1 <<< 161) % modulus) ||| keccak (write 32 a ++ write 32 b)) =
      LP.limit a b := rfl

theorem maximum {v : Nat} (fits : v < modulus) : modulus - 1 - v = 0 ↔ v = modulus - 1 := by
  omega

variable {c : Bytes} {i : Input} {e : Storage.Env} {st t base : Storage.State}
  {a b n cap : Nat} {slots : Nat → Nat}

theorem padded (r : LP.Shared c) {tail : Bytes}
    (h : ReachedFrom {} c i e st cap
      ⟨r.log,[read 32 (c.drop r.transferData),a,b],write 32 n ++ tail⟩ t)
    (rw : e.static = false) (room : cap + 1775 ≤ LP.reserve) (eq : t.current = slots)
    (logs : t.logs = base.logs) :
    Paid c i e st a b n base slots := by
  rw [r.transferTopic] at h
  exact ⟨t,eq,logs,h.logTrue r.emitValid rw room⟩

theorem direct (r : LP.Shared c)
    (h : ReachedFrom {} c i e st cap
      ⟨r.log,[read 32 (c.drop r.transferData),a,b],write 32 n⟩ t)
    (rw : e.static = false) (room : cap + 1775 ≤ LP.reserve) (eq : t.current = slots)
    (logs : t.logs = base.logs) :
    Paid c i e st a b n base slots := by
  rw [r.transferTopic] at h
  exact ⟨t,eq,logs,LP.plainLog r h rw room⟩

macro "verify_spend " frag:term:max " using " "[" mods:ident,* "]" : tactic =>
  `(tactic| (
    intro i e st t a b n rw fits h
    stitch_storage h using [$mods,*] until [LP.Shared.log $frag, LP.Shared.reject $frag]
    all_goals
      first | exact False.elim ((by assumption : ¬161 < 256) (by decide)) | skip
    all_goals
      simp_all only [show 161 < 256 by decide, key, touched, maximum fits, free, false_or,
        true_or, or_true, ↓reduceIte]
      first
      | exact h.abort (LP.Shared.rejectValid $frag) (by simp) (by decide)
      | refine direct $frag h rw (by decide) ?_ rfl
      | refine padded $frag h rw (by decide) ?_ rfl
    all_goals
      first
      | rfl
      | rw [LP.subWord fits (by omega)]; rfl))

open World.Execution

/-- Proof interface of a ledger extension. The generator fills it using
the validity and layout rules of the supplied namespaces. -/
structure Layout where
  policy : Policy
  issuer : DSL.State → Nat
  valid : DSL.State → Prop
  repr : LP.Scope → Storage.State → DSL.State → Prop
  lp : ∀ {s}, valid s → DSL.LP.Valid s
  ledger : ∀ {live t s}, repr live t s → LP.Represents live t s
  owner : ∀ {live t s}, repr live t s → policy = .issuerOrMax → t.current 0 = issuer s
  stable : ∀ s a b n, issuer (DSL.LP.transfer s a b n) = issuer s
  same : ∀ {live t s} {u : Storage.State}, repr live t s → u.current = t.current → repr live u s
  move : ∀ {live t s a b}, repr live t s → a < 2^160 → b < 2^160 → ∀ e n,
    repr live (LP.moved t e a b n) (DSL.LP.transfer s a b n)
  approve : ∀ {live t s a b}, repr live t s → LP.Separate live → live a b → ∀ e n,
    repr live (t.store e (LP.limit a b) n) (DSL.LP.approve s a b n)
  transfer : ∀ {s a n}, valid s → ∀ b, n ≤ DSL.LP.balance s a →
    valid (DSL.LP.transfer s a b n)
  spend : ∀ {s a n}, valid s → ∀ b caller, n ≤ DSL.LP.balance s a →
    valid (DSL.LP.spend s a b caller n)

def outcome (m : Layout) (s : DSL.State) (a b caller n : Nat) (ro : Bool) :=
  if free m.policy (m.issuer s) caller (DSL.LP.allowance s a caller) then
    DSL.LP.sendResult s a b n ro
  else DSL.LP.spendResult s a b caller n ro

/-- Specialize before comparing to the DSL. Otherwise unification can
unfold symbolic calldata while comparing a nested pair of conditionals. -/
theorem metered (m : Layout) (s : DSL.State) (a b caller n : Nat) (ro : Bool)
    (simple : m.policy = .metered) :
    outcome m s a b caller n ro = DSL.LP.spendResult s a b caller n ro := by
  unfold outcome
  rw [simple]
  rfl

theorem start (r : LP.Shared c)
    (h : Reached c i e st 512 ⟨r.fromPair,[Token.arg i 4,Token.arg i 36,1],[]⟩ st) :
    Reached c i e st 529 ⟨r.movePC,[Token.arg i 68,Token.arg i 4,Token.arg i 36,1],[]⟩ st :=
  h.fixed (r.fromArgs i e st _ _)

set_option maxHeartbeats 550000 in
theorem receipt (r : LP.Shared c) (m : Layout) (tail : Tail r m.policy)
    {j : State} {f : World.Frame} {live : LP.Scope} {s : DSL.State}
    (native : World.Calls.precompile f.codeAt = false) (installed : j.ledger.code f.codeAt = c)
    (entry : Reached c (World.Pure.input f) (context j f) (project j f.owner)
      529 ⟨r.movePC,[n,a,b,1],[]⟩ (project j f.owner))
    (ha : a < 2^160) (hb : b < 2^160) (v : m.valid s)
    (rep : m.repr live (project j f.owner) s) (sep : LP.Separate live)
    (pair : live a (context j f).caller) :
    Batch.Leaf.Receipt (fun s t => m.valid s ∧ m.repr live t s)
      (LP.Emitted (context j f) (project j f.owner)) (write 32) LP.reserve j f s
      (outcome m s a b (context j f).caller n (context j f).static) := by
  have exec := LP.move r entry (m.ledger rep) (m.lp v) ha hb
  unfold outcome DSL.LP.sendResult DSL.LP.spendResult
  by_cases short : n > DSL.LP.balance s a
  · simp only [short,↓reduceIte,ite_self] at exec ⊢
    exact .failure (localReceipt native installed exec)
  simp only [short,↓reduceIte,Nat.one_ne_zero] at exec ⊢
  cases ro : (context j f).static with
  | true =>
    simp only [ro,↓reduceIte,ite_self] at exec ⊢
    exact .staticViolation ro (localException native installed (exec _))
  | false =>
    simp only [ro,Bool.false_eq_true,↓reduceIte] at exec ⊢
    let e := context j f
    let t := LP.moved (project j f.owner) e a b n
    have after := m.move rep ha hb e n
    have rd : t.current (LP.limit a e.caller) = DSL.LP.allowance s a e.caller :=
      ((m.ledger after).limits _ _ pair).trans (DSL.LP.allowance_transfer ..)
    have fit : t.current (LP.limit a e.caller) < modulus := by
      rw [rd]; exact (m.lp v).limits _ _
    have policy : free m.policy (t.current 0) e.caller (DSL.LP.allowance s a e.caller) ↔
        free m.policy (m.issuer s) e.caller (DSL.LP.allowance s a e.caller) := by
      cases hs : m.policy with
      | metered => rfl
      | issuerOrMax => rw [m.owner after hs, m.stable]
    have run := tail _ e _ t a b n ro fit exec
    simp only [rd,policy] at run
    have enough := Nat.le_of_not_gt short
    split
    next yes =>
      rw [ite_eq_left yes] at run
      obtain ⟨u,same,logs,bill⟩ := run
      refine .success (by decide) ⟨m.transfer v b enough,m.same (u := LP.logged u e "Transfer" a b n) after same⟩ ?_
        (localReceipt native installed bill)
      unfold LP.logged
      simp only [logs]
      exact .event (by decide)
    next no =>
      rw [ite_eq_right no] at run
      split
      next lack =>
        rw [ite_eq_left lack] at run
        exact .failure (localReceipt native installed run)
      next allow =>
        rw [ite_eq_right allow] at run
        obtain ⟨u,same,logs,bill⟩ := run
        have post : m.repr live (LP.spent t e a n) (DSL.LP.spend s a b e.caller n) := by
          unfold LP.spent
          dsimp only
          rw [rd]
          exact m.approve (m.same after (u := t.touch _) rfl) sep pair e _
        refine .success (by decide) ⟨m.spend v b e.caller enough,m.same (u := LP.logged u e "Transfer" a b n) post same⟩ ?_
          (localReceipt native installed bill)
        unfold LP.logged
        simp only [logs]
        exact .event (by decide)

end FormalEVM.IR.Auto.Allowance
