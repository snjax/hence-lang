import FormalEVM.Liquidity.Emit

namespace FormalEVM.Liquidity.Commit.Operation
open World World.Execution DSL.Examples.Liquidity
open V1.Commit (receipt publish)
set_option maxRecDepth 16000
set_option maxHeartbeats 750000

variable {o : Operation} {s : DSL.State} {p : Process}

theorem bound (o : Operation) (s : DSL.State) (p : Process) :
    (o.meter s p).need ≤ reserve := by
  cases o
  · exact seedBound _ _ _ _
  · exact provideBound _ _ _ _ _ _ _ _
  · exact removeBound _ _ _ _ _ _ _ _ _
  · exact Nat.le_trans (V1.Commit.tradeBound _ _ _ _ _ _ _) (by decide)

theorem model (o : Operation) (h : Represents (project p.journal p.env.owner) s) :
    Represents (o.stored s p) (o.post s p.env.sender.val) := by
  let e := context p.journal p.env
  cases o
  · exact h.seeded e _ _
  · exact h.provided e p.env.sender.isLt _
  · exact h.removed e _
  · exact h.traded e _ _ _

theorem events (o : Operation) (s : DSL.State) (p : Process) :
    (o.stored s p).logs = p.journal.ledger.state.logs ++
      [o.event s p.env.owner.val p.env.sender.val] := by cases o <;> rfl

/-- Exact cost, stipend guard and final journal at every gas budget. -/
theorem execute (o : Operation) (h : Represents (project p.journal p.env.owner) s)
    (installed : image p = code) (w : p.env.readOnly = false)
    (cpu : p.cpu = o.start s (context p.journal p.env)) (ok : o.Valid s p.env)
    (entry : State) :
    eval entry p = some (receipt p (o.meter s p) (o.stored s p) o.answer entry) := by
  cases o with
  | seed a b =>
    obtain ⟨argA,argB,ha,hb⟩ := ok
    subst a b
    exact seedExec installed w cpu ha hb entry
  | provide t =>
    obtain ⟨units,left,right,total,prior⟩ := ok
    subst t
    apply provideExec installed w (x := X s) (y := Y s) (s := S s) cpu left right total _ entry
    rw [h.units p.env.sender.val p.env.sender.isLt]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right prior _) total
  | remove t =>
    obtain ⟨units,hx,hy,enough,prior,word⟩ := ok
    subst t
    have fit := Nat.le_trans enough prior
    exact removeExec installed w cpu hx hy (payout_le fit _) (payout_le fit _)
      fit enough word (Nat.lt_of_le_of_lt prior word) entry
  | trade d buy dx dy =>
    obtain ⟨hx,le,hy⟩ := ok
    exact tradeExec installed w (d := d) (buy := buy) cpu hx le
      (Nat.lt_of_le_of_lt (Nat.sub_le ..) hy) entry

/-- The two token calls have already succeeded. Failure to complete the
    parent restores the enclosing checkpoint. Success publishes the exact
    storage projection, appends one ABI event, and releases the lock. -/
theorem resolve (o : Operation) (h : Represents (project p.journal p.env.owner) s)
    (installed : image p = code) (w : p.env.readOnly = false)
    (cpu : p.cpu = o.start s (context p.journal p.env)) (ok : o.Valid s p.env)
    (entry : State) :
    (eval entry p = some ⟨entry,.exception,0,p.observations⟩ ∧ p.env.gas < reserve) ∨
      ∃ out, eval entry p = some out ∧ o.Receipt s p out := by
  have run := o.execute h installed w cpu ok entry
  rw [receipt] at run
  split at run
  next short => exact .inl ⟨run,Nat.lt_of_lt_of_le short (o.bound s p)⟩
  next enough =>
    refine .inr ⟨_,run,rfl,Nat.le_of_not_gt enough,rfl,rfl,rfl,?_,?_,o.events s p,emits ok⟩
    · change Represents (project (patch p.journal p.env.owner (o.stored s p)) p.env.owner) _
      rw [project_patch]
      exact o.model h
    · simp [publish,writeTransient]

end FormalEVM.Liquidity.Commit.Operation
