import FormalEVM.DSL.Examples.LiquidityRights
import FormalEVM.Liquidity.HistoryWorld

namespace FormalEVM.Liquidity.HistoryWorld
open World World.Execution DSL.Examples.Liquidity
set_option maxRecDepth 13000
set_option maxHeartbeats 500000

/-- Reconstruct the successful pool requests from raw frames and receipts.
    Failed calls and direct token calls do not alter LP entitlements. -/
def labels (calls : List Invocation) (rs : List Outcome) : List LPCall :=
  (requests calls rs).map fun q => ⟨q.name,q.args,q.sender⟩

variable {k : Scopes} {j final : State} {z last : System}
  {calls : List Invocation} {rs : List Outcome}

theorem activity (run : Explains (Linked k) (Step Pool k) calls j z rs final last) :
    Activity z.pool (labels calls rs) last.pool := by
  unfold labels
  induction run with
  | nil => exact .nil _
  | @cons i rest j z a t tail final last _ _ _ step _ ih =>
    cases step with
    | tokenA visit _ | tokenB visit _ =>
      have other : i.frame.owner ≠ 256 := by rw [visit.owner]; decide
      simp only [requests,other,false_and,↓reduceIte]
      exact ih
    | pool loc proof =>
      cases refines proof with
      | aborted bad =>
        simp only [requests,bad,Bool.false_eq_true,and_false,↓reduceIte]
        exact ih
      | @committed t m replies response n dec spec ok returned paid =>
        have success : a.exit.success = true := by rw [returned]; rfl
        simp only [requests,loc.owner,success,and_self,↓reduceIte,checked.located dec.2.1,
          Option.map_some,Option.toList_some,List.cons_append,List.nil_append,List.map_cons]
        exact .cons (static := i.frame.readOnly) spec ⟨n,ok⟩ ih

/-- Any previously valid withdrawal of a retained lot still executes with
    its original minima after any number of no-trade requests. Includes
    both actual ERC-20 payouts, logs, gas caps and the parent commit.
    The future call must be in scope, unlocked, mutable and adequately funded. -/
theorem redeem {f : Frame} (run : Explains (Linked k) (Step Pool k) calls j z rs final last)
    (loc : AtPool f) (scope : Tracked k f.sender.val) (free : Free final f)
    (dec : Decodes .remove (Pure.input f)) (rw : f.readOnly = false)
    (room : final.depth + 1 ≤ 1024) (prior : Change.Allowed .remove f z.pool)
    (held : Retained (labels calls rs) f.sender.val (U z.pool f.sender.val) (Change.units f))
    (quiet : ∀ q ∈ labels calls rs, LPCall.noTrade q) :
    Claims z.pool last.pool (Change.units f) ∧
      ∀ gas, Job.remove.cost final f last.pool + (Order.reserve + Job.finalBudget) ≤ gas →
        Job.remove.Success k last final {f with gas} := by
  have pre : Linked k j z := by cases run <;> assumption
  have post : Linked k final last := by
    clear prior held quiet pre free room
    induction run with
    | nil => assumption
    | cons _ _ _ _ _ ih => exact ih
  obtain ⟨pos,_,nz,different,loA,loB,payable⟩ := prior
  obtain ⟨_,units,_,better⟩ := (activity run).protect pre.valid.pool.valid pos held
  obtain ⟨a,b⟩ := better quiet
  have enabled : Job.remove.allowed f last.pool :=
    ⟨pos,units,nz,different,Nat.le_trans loA a,Nat.le_trans loB b,
      Nat.lt_of_lt_of_le payable (Nat.add_le_add a b)⟩
  exact ⟨⟨a,b⟩,Job.sufficient (t := .remove) post loc scope free dec enabled rw room (by trivial)⟩

end FormalEVM.Liquidity.HistoryWorld

namespace FormalEVM.Liquidity.Creation
open World World.Execution HistoryWorld DSL.Examples.Liquidity
set_option maxRecDepth 13000

/-- An external observer can reconstruct any LP storage word from
    successful requests alone, starting at the three actual deployments. -/
theorem reconcile {pool left right : Request} {calls : List Invocation}
    {rs : List Outcome} {final : State} (ok : preflight pool left right calls = true)
    (run : execute pool left right calls = some (rs,final)) (who : Nat) (addr : who < 2^160) :
    final.ledger.state.current 256 (slotOf who) + ((labels calls rs).map (·.spent who)).sum =
      ((labels calls rs).map (·.received who)).sum := by
  obtain ⟨j,last,steps,post⟩ := explained ok run
  have h := (activity steps).reconcile Valid.initial who
  change (project final 256).current (slotOf who) + _ = _
  rw [post.pool.units who addr]
  change U last.pool who + _ = 0 + _ at h
  rw [Nat.zero_add] at h
  exact h

end FormalEVM.Liquidity.Creation
