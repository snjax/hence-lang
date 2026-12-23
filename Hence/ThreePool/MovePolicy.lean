import Hence.DSL.Fixed.StrictCalls
import Hence.ThreePool.ResultBounds
import Hence.ThreePool.Storage

/-! One structural check for the mutable rows of the deployed source.
Token reads and writes may touch only the current frame's participants. -/
namespace Hence.ThreePool.MovePolicy
open DSL.Fixed DSL.ThreePool IR.Auto.FrameProof

set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

def policy (multi : Bool) (s : Pool) (c : Context) (q : Request) :=
  (multi = true ∧ q.target = s.token ∧ q.method ∈ [Assets.totalSupply,Assets.issue,Assets.redeem]) ∨
  (q.target ∈ [s.coins.x,s.coins.y,s.coins.z] ∧
   q.method ∈ [Assets.balanceOf,Assets.transfer,Assets.transferFrom] ∧
   (if q.method.view then q.args else q.args.dropLast) ⊆ [c.self,c.sender])

variable {s : Pool} {c : Context} {i : Nat}
theorem coin (h : i < 3) : s.coins.get i ∈ [s.coins.x,s.coins.y,s.coins.z] := by
  match i with
  | 0 => exact .head _
  | 1 => exact .tail _ (.head _)
  | 2 => exact .tail _ (.tail _ (.head _))
  | _+3 => omega

-- Expose each wrapper once. The continuation and ABI are checked by
-- definitional equality, including the legacy optional acknowledgement.
theorem read_eq (q : Request) : Assets.read q = Flow.StrictCalls.readWord q := rfl
theorem move_eq (q : Request) (allow : Bool) :
    Assets.move q allow = Flow.StrictCalls.ack q allow := rfl

theorem coinPolicy {multi : Bool} {method : Header} {args : List Nat} (idx : i < 3)
    (head : method ∈ [Assets.balanceOf,Assets.transfer,Assets.transferFrom])
    (use : (if method.view then args else args.dropLast) ⊆ [c.self,c.sender]) :
    policy multi s c ⟨s.coins.get i,method,args⟩ := Or.inr ⟨coin idx,head,use⟩

theorem lpPolicy {method : Header} {args : List Nat}
    (head : method ∈ [Assets.totalSupply,Assets.issue,Assets.redeem]) :
    policy true s c ⟨s.token,method,args⟩ := Or.inl ⟨rfl,rfl,head⟩

local macro "check_move" : tactic =>
  `(tactic| (
    verify_strict_calls [Pool.surplus,Pool.funds,Pool.pay,Pool.supply,Pool.issue,
      Pool.redeem,Pool.one,Pool.collect,each,allCoins,read_eq,move_eq]
    all_goals first
      | (with_reducible refine coinPolicy ?_ ?_ ?_)
      | (with_reducible refine lpPolicy ?_)
      | skip
    all_goals first
      | assumption
      | (exact .head _)
      | (exact .tail _ (.head _))
      | (exact .tail _ (.tail _ (.head _)))
      | option_word
      | (solve_by_elim only [*])
      | decide
      | (solve | simp [Assets.balanceOf,Assets.transferFrom,Assets.transfer])
  ))

def rows := (sequenceRows ++ tradeRows) ++
  (depositRows ++ removeRows ++ imbalanceRows ++ singleWriteRows)

local macro "check_rows" : tactic =>
  `(tactic| (
  repeat' first
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    | check_move
  ))

theorem allMoves : ∀ d ∈ pick methods rows, Endpoint.StrictCalls (policy true) d := by
  check_rows

-- The cheaper price bound for these methods excludes all share-token calls.
theorem coinsOnly : ∀ d ∈ pick methods (sequenceRows ++ tradeRows),
    Endpoint.StrictCalls (policy false) d := by
  check_rows

end Hence.ThreePool.MovePolicy
