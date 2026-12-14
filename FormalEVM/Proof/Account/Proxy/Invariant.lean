import FormalEVM.Proof.Account.Proxy.Response

namespace FormalEVM.Proof.Account.Proxy
open World World.Execution
set_option maxRecDepth 8000

structure Snapshot where
  active : Bool
  book : DSL.State

def origin : Snapshot := ⟨false,DSL.empty⟩

structure Ready (d : Config) (target : Address) (old fresh : Bytes) (slot : String)
    (j : State) (z : Snapshot) : Prop where
  proxy : j.ledger.code target = d.runtime
  first : j.ledger.code d.first = old
  second : j.ledger.code d.second = fresh
  native : Calls.precompile target = false
  native1 : Calls.precompile d.first = false
  native2 : Calls.precompile d.second = false
  version : j.ledger.state.current target tag = z.active.toNat
  rep : Represents slot (project j target) z.book

def Outside (target : Address) (j after : State) : Prop :=
  ∀ a k, a ≠ target ∨ (2^160 ≤ k ∧ k ≠ tag) →
    after.ledger.state.current a k = j.ledger.state.current a k

def MayUpgrade (d : Config) (f : Frame) : Prop :=
  EVM.read 4 f.data = selector ∧ 4 ≤ f.data.length ∧
  f.sender = d.admin ∧ f.value = 0 ∧ f.readOnly = false

/-- Changes of the proxy's physical store, classified by the frame's real exit. -/
inductive Effect (d : Config) (c c' : DSL.Contract)
    (j : State) (z : Snapshot) (f : Frame) (a : Outcome) (t : Snapshot) : Prop where
  | failure (kind : a.exit = .exception ∨ a.exit = .reverted []) (rolled : a.pending = j)
      (same : t = z)
  | upgrade (authorized : MayUpgrade d f) (done : a.exit = .returned [])
      (only : ∀ addr k, addr ≠ f.owner ∨ k ≠ tag →
        a.pending.ledger.state.current addr k = j.ledger.state.current addr k)
      (next : t = ⟨true,z.book⟩)
  | method (ordinary : EVM.read 4 f.data ≠ selector) {data}
      (done : a.exit = .returned data) (isolated : Isolated j f a)
      (stable : t.active = z.active)
      (effect : Succeeded (if z.active then c' else c) z.book f data t.book)

variable {d : Config} {target : Address} {old fresh : Bytes} {slot v u : String}
    {c c' : DSL.Contract} {j : State} {z t : Snapshot} {f : Frame} {a : Outcome}
    {e : DSL.Expr} {g h : Bool}

theorem Ready.enter (ready : Ready d target old fresh slot j z) (o : Opening) :
    Ready d target old fresh slot (o.enter j) z :=
  ⟨ready.proxy,ready.first,ready.second,ready.native,ready.native1,ready.native2,
    ready.version,ready.rep⟩

theorem Ready.publish (ready : Ready d target old fresh slot j z)
    (st : EVM.Storage.State) (version : st.current tag = t.active.toNat)
    (rep : Represents slot st t.book) :
    Ready d target old fresh slot (patch j target st) t := by
  refine ⟨ready.proxy,ready.first,ready.second,ready.native,ready.native1,ready.native2,?_,?_⟩
  · simp only [patch,ite_true,version]
  · rw [project_patch]; exact rep

theorem Effect.outside (effect : Effect d c c' j z f a t) :
    Outside f.owner j a.pending := by
  intro addr k hk
  cases effect with
  | failure _ rolled _ => rw [rolled]
  | upgrade _ _ only _ => exact only addr k (hk.imp_right And.right)
  | method _ _ isolated _ _ =>
    apply isolated
    exact hk.imp_right (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le f.sender.isLt h.1))

theorem Effect.changed (effect : Effect d c c' j z f a t) (change : t.active ≠ z.active) :
    MayUpgrade d f ∧ a.exit = .returned [] ∧ z.active = false ∧ t.active = true ∧
    t.book = z.book := by
  cases effect with
  | failure _ _ same => exact False.elim (change (congrArg Snapshot.active same))
  | method _ _ _ same _ => exact False.elim (change same)
  | upgrade ok done _ next =>
    subst t
    refine ⟨ok,done,?_,rfl,rfl⟩
    cases flag : z.active
    · rfl
    · exact False.elim (change flag.symm)

theorem Effect.committed (effect : Effect d c c' j z f a t)
    (source : DSL.Account.Shape c slot v u e g) (dest : DSL.Account.Shape c' slot v u e h)
    (diff : EVM.methodID (v ++ "(address)") ≠ EVM.methodID (u ++ "(uint256)"))
    (clean : EVM.methodID (u ++ "(uint256)") ≠ selector) :
    DSL.Account.Committed c u z.book (Account.accepted u f a) t.book := by
  cases effect with
  | failure kind _ same =>
    have bad : a.exit.success = false := by rcases kind with x|x <;> rw [x] <;> rfl
    rw [Account.accepted,ite_eq_right (by simp [bad]),same]
    exact .nil
  | upgrade ok _ _ next =>
    rw [Account.accepted,ite_eq_right (fun h => clean (h.2.symm.trans ok.1)),next]
    exact .nil
  | method _ done _ _ success =>
    split at success
    · exact (success.committed dest diff done).transport dest source
    · exact success.committed source diff done

end FormalEVM.Proof.Account.Proxy
