import FormalEVM.Upgrade.History

namespace FormalEVM.Upgrade
open EVM World.Examples.Quota
set_option maxRecDepth 5000

/-- Independent statement of rights for a correctly decoded request,
    before charging gas or limiting the depth of a delegated call. -/
def Allowed (s : DSL.State) (e : Storage.Env) (i : Input) : Method → Prop
  | .setLimit => e.caller = s admin ∧ s version = 1 ∧ arg i 1 ≤ 10^24 ∧ e.static = false
  | .upgrade => e.caller = s admin ∧ s version = 1 ∧ e.static = false
  | .consume => s version = 2 ∧ s (used e.caller) + arg i 0 ≤ s (limit e.caller) ∧ e.static = false
  | .available => True

def effect (s : DSL.State) (e : Storage.Env) (i : Input) : Method → DSL.State
  | .setLimit => DSL.replace s (limit (arg i 0)) (arg i 1)
  | .upgrade => switched s
  | .consume => DSL.replace s (used e.caller) (s (used e.caller) + arg i 0)
  | .available => s

def answer (s : DSL.State) (i : Input) : Method → Nat
  | .available => s (limit (arg i 0)) - s (used (arg i 0))
  | _ => 0

variable {s t : DSL.State} {e : Storage.Env} {i : Input} {m : Method} {out : DSL.Outcome}

private theorem realized {p : DSL.Plan}
    (call : protocol.admits (method m).name (context m i e s) [] out t)
    (exec : (method m).execute (context m i e s) [] = some p) :
    out = p.toOutcome ∧ p.realizes protocol s t := by
  obtain ⟨_,_,_,spec⟩ := call
  rw [lookup] at spec
  obtain ⟨q,hq,ho,ht⟩ := spec
  rw [exec] at hq
  cases Option.some.inj hq
  exact ⟨ho,ht⟩

theorem rights (hit : Matches m i)
    (call : protocol.admits (method m).name (context m i e s) [] out t) :
    (∀ v, out.result = .success v ↔ Allowed s e i m ∧ v = answer s i m) ∧
      (Allowed s e i m → t = effect s e i m) := by
  have valid : protocol.invariant s := call.2.2.1
  cases m with
  | setLimit =>
    obtain ⟨rfl,post⟩ := realized call (setExec s e hit)
    simp only [Allowed,effect,answer,setPlan] at post ⊢
    split
    next ok =>
      split
      next readonly => simp [blocked,readonly]
      next writable =>
        rw [ite_eq_left ok,ite_eq_right writable] at post
        have can : e.static = false := Bool.eq_false_iff.mpr writable
        refine ⟨by simp [ok.1,ok.2.1,ok.2.2,can,eq_comm],?_⟩
        intro _
        funext k
        exact post.1.agree (setEquations _ _ _) (by simp)
    next bad => simp [denied]; grind
  | consume =>
    obtain ⟨rfl,post⟩ := realized call (spendExec s e i)
    simp only [Allowed,effect,answer,spendPlan] at post ⊢
    split
    next ok =>
      split
      next readonly => simp [blocked,readonly]
      next writable =>
        rw [ite_eq_left ok,ite_eq_right writable] at post
        have can : e.static = false := Bool.eq_false_iff.mpr writable
        refine ⟨by simp [ok.1,ok.2,can,eq_comm],?_⟩
        intro _
        funext k
        exact post.1.agree (spendEquations _ _ _) (by simp)
    next bad => simp [denied]; grind
  | available =>
    obtain ⟨rfl,post⟩ := realized call (viewExec valid e hit)
    refine ⟨by simp [Allowed,answer,viewPlan,eq_comm],?_⟩
    intro _
    funext k
    exact post.1.frame (by simp [viewPlan])
  | upgrade =>
    obtain ⟨_,rfl,eq⟩ := (upgrade_exact (c := context .upgrade i e s) valid call.2.1 [] _ _).mp call
    simp only [Allowed,effect,answer,plan,context,show args .upgrade i = [] from rfl,
      true_and] at eq ⊢
    split
    next ok =>
      cases w : e.static <;> simp [accepted,blocked,w,ok.1,ok.2,eq_comm] at eq ⊢ <;> grind
    next bad => simp [denied]; grind

/-- Every pre-existing user's full quota becomes consumable, and neither
    administrative operation is available any more. -/
theorem afterUpgrade {creator : World.Address} (reach : Reachable creator s)
    (one : s version = 1) (e : Storage.Env) (i : Input) :
    (Allowed (switched s) e i .consume ↔ arg i 0 ≤ s (limit e.caller) ∧ e.static = false) ∧
    Allowed (switched s) e i .available ∧
    answer (switched s) i .available = s (limit (arg i 0)) ∧
    ¬Allowed (switched s) e i .setLimit ∧ ¬Allowed (switched s) e i .upgrade := by
  have fresh := (history reach).2.2 one
  simp [Allowed,answer,switched,used,limit,version] at fresh ⊢
  simp [fresh]

/-- An exact successful transition, including the storage frame and user rights. -/
structure Applied (creator : World.Address) (s : DSL.State) (i : Input) (e : Storage.Env)
    (st : Storage.State) (m : Method) (post : Storage.State) : Prop where
  hit : Matches m i
  allowed : Allowed s e i m
  admission : protocol.admits (method m).name (context m i e s) []
    ⟨.success (answer s i m),[]⟩ (effect s e i m)
  reach : Reachable creator (effect s e i m)
  model : Represents post (effect s e i m)
  logs : post.logs = st.logs
  frame : ∀ k, some k ≠ target i e m → post.current k = st.current k

def Succeeds (r : Storage.Outcome) : Prop :=
  ∃ bs left, r.1 = .done false bs left

/-- The success threshold is selected independently of the call's gas.
    For a forbidden call no budget can cause a successful return. -/
inductive Profile (image : Bytes) (creator : World.Address) (s : DSL.State)
    (i : Input) (e : Storage.Env) (st : Storage.State) (m : Method) : Prop where
  | allow {need cost post} (enough : cost ≤ need)
      (done : Applied creator s i e st m post)
      (run : ∀ gas, Storage.run image i e gas st =
        if gas < need then (.exception,st)
        else (.done false (payload m (answer s i m)) (gas-cost),post))
  | deny (forbidden : ¬Allowed s e i m)
      (run : ∀ gas, ¬Succeeds (Storage.run image i e gas st) ∧
        (Storage.run image i e gas st).2 = st)

variable {image : Bytes} {creator : World.Address} {st : Storage.State}

theorem profile (reach : Reachable creator s) (hit : Matches m i)
    (call : protocol.admits (method m).name (context m i e s) [] out t)
    (receipt : ReceiptFor image i e st s m out t) :
    Profile image creator s i e st m := by
  have proof := rights hit call
  cases receipt with
  | @commit v cost need post t _ enough model logs frame run =>
    obtain ⟨allowed,eq⟩ := (proof.1 v).mp rfl
    have ht := proof.2 allowed
    subst v t
    exact .allow enough ⟨hit,allowed,call,.step reach call,model,logs,frame⟩ run
  | revert run =>
    refine .deny (fun ok => by cases (proof.1 _).mpr ⟨ok,rfl⟩) ?_
    intro gas
    rw [run]
    split <;> simp [Succeeds]
  | readonly _ run =>
    refine .deny (fun ok => by cases (proof.1 _).mpr ⟨ok,rfl⟩) ?_
    intro gas
    rw [run]
    simp [Succeeds]

theorem Profile.available (p : Profile image creator s i e st m) :
    ∃ need, ∀ gas, Succeeds (Storage.run image i e gas st) ↔
      Allowed s e i m ∧ need ≤ gas := by
  cases p with
  | @allow need cost post _ done run =>
    refine ⟨need,fun gas => ?_⟩
    rw [run]
    split <;> simp [Succeeds,done.allowed] <;> omega
  | deny forbidden no =>
    exact ⟨0,fun gas => by simp [(no gas).1,forbidden]⟩

theorem available (reach : Reachable creator s) (rep : Represents st s) (hit : Matches m i)
    (env : e.Valid) :
    ∃ need, ∀ gas, Succeeds (Storage.run code i e gas st) ↔
      Allowed s e i m ∧ need ≤ gas := by
  obtain ⟨_,_,call,receipt⟩ := methods reach rep hit env
  exact (profile reach hit call receipt).available

end FormalEVM.Upgrade
