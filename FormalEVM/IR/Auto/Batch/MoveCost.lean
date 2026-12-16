import FormalEVM.IR.Auto.Remote.Sequence.LocalBound
import FormalEVM.IR.Auto.Batch.ReadPlan

namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof
open FrameProof.Remote (Point payment fund calldata)
open FrameProof.Remote.Sequence (Trace Kind)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

private def live : Trace → Bool
  | .revert | .reason => false
  | _ => true

def exits (tr : Trace) := tr.frontier.filter live

private def lastExit : Trace → Option Nat
  | .done => some 104
  | _ => none

def nextMove : Trace → Option (AbiCall.Ack × Trace)
  | .move mode _ _ tail => some (mode,tail)
  | _ => none

def nextQuery : Trace → Option (StaticRead.Resume × Trace)
  | .invoke _ ret tail => some (.jump ret,tail)
  | .direct _ tail => some (.direct 0 false,tail)
  | _ => none

/-- Different local paths may feed the same remaining call schedule.
    No live continuation is dropped when their plans disagree. -/
def movePlan : List Header → Trace → Option (List FuelStep)
  | [], tr => do
    let n ← tr.localLimit
    let k ← commonPlan (exits tr) lastExit
    return [.localPath (n+k) (n+k)]
  | h::hs, tr => do
    let n ← tr.localLimit
    if h.view then
      let (resume,rest) ← Branch.highest FuelStep.before (planAfter nextQuery (movePlan hs)) (exits tr)
      return .localPath n n :: .read h resume :: rest
    else
      let (mode,rest) ← Branch.highest FuelStep.before (planAfter nextMove (movePlan hs)) (exits tr)
      return .localPath n n :: .move h mode :: rest

def moveEstimate (methods : List Header) (tr : Trace) :=
  (movePlan methods tr).bind (fun steps => estimate steps)

/-- Each step must fund the continuation actually selected by the model.
The fixed schedule and the variable-length tree use the same rule. -/
def Covers : List Header → Trace → Nat → Prop
  | [], tr, gas => ∃ n, tr.localLimit = some n ∧ n + 104 ≤ gas
  | h::hs, tr, gas => ∃ n b, tr.localLimit = some n ∧ n + b ≤ gas ∧
      ∀ edge ∈ exits tr, if h.view then
        ∀ ret more, nextQuery edge = some (ret,more) →
          ∃ k, queryBudget h ret k ≤ b ∧ Covers hs more k
      else
        ∀ mode more, nextMove edge = some (mode,more) →
          ∃ k, moveBudget mode k ≤ b ∧ Covers hs more k

private theorem finalPrice {xs : List Trace} {k : Nat}
    (ok : commonPlan xs lastExit = some k) : k = 104 := by
  cases xs with
  | nil => contradiction
  | cons e es =>
    have eq := commonPlan_at ok (List.mem_cons_self (a:=e) (l:=es))
    cases e <;> simp only [lastExit, reduceCtorEq, Option.some.injEq] at eq
    exact eq.symm

theorem planCovers {hs : List Header} {tr : Trace} {steps : List FuelStep}
    (ok : movePlan hs tr = some steps) : Covers hs tr (steps.foldr FuelStep.before 0) := by
  induction hs generalizing tr steps with
  | nil =>
    simp only [movePlan,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨n,price,k,done,rfl⟩ := ok
    exact ⟨n,price,by simp [FuelStep.before,Remote.Reserve.localCost,finalPrice done]⟩
  | cons h hs ih =>
    cases v : h.view <;>
      simp only [movePlan,v,Bool.false_eq_true,↓reduceIte,bind,pure,
        Option.bind_eq_some_iff,Option.some.injEq] at ok <;>
      obtain ⟨n,price,⟨r,rest⟩,all,rfl⟩ := ok
    · refine ⟨n,moveBudget r (rest.foldr FuelStep.before 0),price,
        by simp [FuelStep.before, Remote.Reserve.localCost],?_⟩
      intro edge mem
      simp only [v,Bool.false_eq_true,↓reduceIte]
      intro mode more got
      obtain ⟨t,steps,call,plan,bound⟩ := Branch.forkPlan_at all mem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (got.symm.trans call))
      exact ⟨_,by unfold moveBudget Remote.Reserve.call; omega,ih plan⟩
    · refine ⟨n,queryBudget h r (rest.foldr FuelStep.before 0),price,
        by simp [FuelStep.before, Remote.Reserve.localCost],?_⟩
      intro edge mem
      simp only [v,↓reduceIte]
      intro ret more got
      obtain ⟨t,steps,call,plan,bound⟩ := Branch.forkPlan_at all mem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (got.symm.trans call))
      exact ⟨_,by simp only [queryBudget,Remote.Reserve.call]; omega,ih plan⟩

namespace MoveTree

/-- Selector recovery is unnecessary here. All admitted getters have
one of these prices, and PredictedMoves checks support at each step. -/
def readCap := max (max (173 + Storage.sloadCost false) (266 + Storage.sloadCost false))
    (Token.fee .totalSupply + Token.Metadata.cost .totalSupply)

def read (ret : StaticRead.Resume) := Remote.Reserve.call 2602 readCap readCap ret.cost

def edgeCost (next : Trace → Option Nat) : Trace → Option Nat
  | .done => some 104
  | .invoke _ ret t => (next t).map (read (.jump ret))
  | .direct _ t => (next t).map (read (.direct 0 false))
  | .move mode _ _ t => (next t).map (moveBudget mode)
  | _ => none

def maximum (price : Trace → Option Nat) : List Trace → Option Nat
  | [] => some 104
  | e::es => do return max (← price e) (← maximum price es)

/-- Bound the recursion by the actual call nesting of the lifted tree. -/
def levels : Trace → Nat
  | .op _ t | .self t | .word _ t | .boundedLoad _ t | .mload t | .mstore t | .log _ t
  | .msize t | .mul t | .shl t | .shr t | .calc _ _ t | .kernel _ _ t => levels t
  | .branch _ a b => max (levels a) (levels b)
  | .invoke _ _ t | .direct _ t | .move _ _ _ t => levels t + 1
  | .done | .revert | .reason => 1

def price : Nat → Trace → Option Nat
  | 0, _ => none
  | fuel+1, tr => do
    let here ← tr.localLimit
    let edges := exits tr
    if edges.isEmpty then none else
      return here + (← maximum (edgeCost (price fuel)) edges)

private theorem read_bound (h : Header) (ret : StaticRead.Resume) (tail : Nat) :
    queryBudget h ret tail ≤ read ret tail := by
  have le : queryCost h ≤ readCap := by
    unfold readCap queryCost
    split <;> omega
  simp only [queryBudget,read,Remote.Reserve.call,Remote.Reserve.inverse]
  omega

private theorem bounded {f : Trace → Option Nat} {xs : List Trace} {n : Nat}
    (ok : maximum f xs = some n) :
    104 ≤ n ∧ ∀ e ∈ xs, ∃ k, f e = some k ∧ k ≤ n := by
  induction xs generalizing n with
  | nil => simp [maximum] at ok; simp [← ok]
  | cons e es ih =>
    simp only [maximum,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨a,first,b,rest,rfl⟩ := ok
    obtain ⟨lo,hi⟩ := ih rest
    refine ⟨by omega,?_⟩
    intro t mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨a,first,by omega⟩
    obtain ⟨m,got,le⟩ := hi _ later
    exact ⟨m,got,by omega⟩

theorem covers {fuel n : Nat} {tr : Trace} (ok : price fuel tr = some n) (hs : List Header) :
    Covers hs tr n := by
  induction fuel generalizing tr n hs with
  | zero => contradiction
  | succ fuel ih =>
    rw [price] at ok
    simp only [bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨a,localEq,ok⟩ := ok
    split at ok <;> try contradiction
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at ok
    obtain ⟨b,hi,rfl⟩ := ok
    obtain ⟨done,all⟩ := bounded hi
    cases hs with
    | nil => exact ⟨a,localEq,by omega⟩
    | cons h hs =>
      refine ⟨a,b,localEq,Nat.le_refl _,?_⟩
      intro edge mem
      obtain ⟨m,bill,le⟩ := all _ mem
      split
      · intro ret more call
        have eq : (price fuel more).map (read ret) = some m := by
          unfold nextQuery at call
          split at call <;> try contradiction
          all_goals
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj call)
            exact bill
        obtain ⟨k,p,rfl⟩ := Option.map_eq_some_iff.mp eq
        exact ⟨k,Nat.le_trans (read_bound h ret k) le,ih p hs⟩
      · intro mode more call
        unfold nextMove at call
        split at call <;> try contradiction
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj call)
        rw [edgeCost] at bill
        obtain ⟨k,p,rfl⟩ := Option.map_eq_some_iff.mp bill
        exact ⟨k,le,ih p hs⟩

end MoveTree

/-- Conditional on PredictedMoves. Handles optional transfers and reads
with different guards and call counts on the live branches. -/
def moveTreeEstimate (tr : Trace) := MoveTree.price (MoveTree.levels tr) tr

/-- The two estimators share the complete frame and table certificate. -/
structure MovePricing where
  quote : List Header → Trace → Option Nat
  sound : ∀ {hs tr n}, quote hs tr = some n → Covers hs tr n

def orderedMoves : MovePricing := ⟨moveEstimate, by
  intro hs tr n h
  obtain ⟨steps,ok,price⟩ := Option.bind_eq_some_iff.mp h
  unfold estimate at price
  split at price <;> try contradiction
  cases Option.some.inj price
  exact planCovers ok⟩

def optionalMoves : MovePricing := ⟨fun _ => moveTreeEstimate,fun {_ _ _} ok => MoveTree.covers ok _⟩

end FormalEVM.IR.Auto.Batch.Timed.Calls
