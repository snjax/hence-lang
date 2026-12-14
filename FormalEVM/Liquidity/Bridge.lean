import FormalEVM.Liquidity.Route
import FormalEVM.Liquidity.Agreement
import FormalEVM.Liquidity.Batch
import FormalEVM.Liquidity.Publish
import FormalEVM.V1.Publish

namespace FormalEVM.Liquidity.Job
open World World.Execution DSL.Examples.Liquidity
open FormalEVM.V1 (amount limit dx dy result sizes Returned)
set_option maxRecDepth 9000
set_option maxHeartbeats 340000
attribute [local irreducible] EVM.write EVM.read

variable {k : Scopes} {t : Job} {p q : Process} {z : System} {f : Frame}
  {a b : Outcome} {s sa sb : DSL.State}

theorem frame (h : (t.order p.env s).Kept p q) (loc : AtPool p.env) :
    (t.routed q).cpu = (t.operation p.env s).start s (context q.journal q.env) := by
  change t.routeFrame q.cpu = _
  rw [h.cpu,h.env]
  have pool := loc.fixed
  cases t <;>
    simp only [routeFrame,order,operation,Commit.Operation.start,Order.second,Order.stack,Site.doneFrame,
      Order.pull,Order.send,Packet.tail,Packet.short,V1.Packet.w2,V1.Packet.w3,pool,
      List.append_assoc,Commit.provideStart,Commit.removeStart,V1.Commit.tradeStart,
      Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,ite_true,Bool.false_eq_true,
      ite_false,List.append_nil] <;> rfl

theorem stored (t : Job) (s : DSL.State) (f : Frame) :
    (t.operation f s).post s f.sender.val = t.post f s := by cases t <;> rfl

theorem output (t : Job) (s : DSL.State) (f : Frame) :
    (t.operation f s).answer = t.answer f s := by cases t <;> rfl

theorem logs (t : Job) (s : DSL.State) (f : Frame) :
    (t.plan f s).toOutcome.logs = [(t.operation f s).log s f.sender.val] := by
  cases t with
  | seed | provide | remove => rfl
  | trade d buy => cases d <;> rfl

private theorem fit {n : Nat} (bound : n ≤ 10^24) : n < 2^128 :=
  Nat.lt_of_le_of_lt bound (by decide)

private theorem seedBound {s a b : DSL.State} {lp x y : Nat}
    (h : Custody (DSL.Examples.Liquidity.seed s lp x y) a b) : x < 2^128 ∧ y < 2^128 :=
  ⟨fit h.bounds.1,fit h.bounds.2⟩

private theorem depositBound {s a b : DSL.State} {lp n : Nat}
    (h : Custody (DSL.Examples.Liquidity.provide s lp n) a b) :
    X s + charge (X s) n (S s) < 2^128 ∧ Y s + charge (Y s) n (S s) < 2^128 ∧ S s + n < EVM.modulus :=
  ⟨fit h.bounds.1,fit h.bounds.2,Nat.lt_of_le_of_lt h.limit (by decide : 10^36 < EVM.modulus)⟩

theorem safe (h : Bounds s) (ok : t.allowed f s)
    (post : Custody (t.post f s) sa sb) (same : q.env = {f with gas := q.env.gas}) :
    (t.operation f s).Valid s q.env := by
  rw [same]
  cases t with
  | seed =>
    exact ⟨rfl,rfl,seedBound (s := s) (lp := f.sender.val) (x := amount f) (y := limit f) post⟩
  | provide =>
    have b := depositBound (s := s) (lp := f.sender.val) (n := amount f) post
    exact ⟨rfl,b.1,b.2.1,b.2.2,h.valid.limit f.sender.val⟩
  | remove =>
    change Change.Allowed .remove f s at ok
    exact ⟨rfl,h.low,fit h.b,ok.2.1,h.valid.limit f.sender.val,Nat.lt_of_le_of_lt h.shares (by decide : 10^36 < EVM.modulus)⟩
  | trade d buy =>
    have next : Bounds ((trade d buy).post f s) :=
      ⟨post.pool.valid,post.bounds.1,post.bounds.2,post.limit⟩
    have x := (next.reserves d).1
    rw [Job.post,DSL.Examples.V1.Direction.reserveIn] at x
    exact ⟨fit x,(sizes f d buy s (h.reserves d).2 ok).2.2,fit (h.reserves d).2⟩

private theorem encoded (buy : Bool) {x y : Nat} (a : x < 2^256) (b : y < 2^256) :
    Returned .uint (result buy x y) (V1.Commit.reply buy x y) := by
  cases buy
  · exact Returned.uint b
  · exact Returned.uint a

theorem answerABI (h : Linked k p.journal z) (ok : t.allowed p.env z.pool) :
    ∃ n, (t.plan p.env z.pool).toOutcome.result = .success n ∧
      Returned (method t.api).output n (t.answer p.env z.pool) := by
  cases t with
  | seed | provide | remove => exact ⟨0,rfl,.unit⟩
  | trade d buy =>
    obtain ⟨inSize,outSize,_⟩ := sizes p.env d buy z.pool (h.bounds.reserves d).2 ok
    refine ⟨result buy (dx d buy p.env z.pool) (dy d buy p.env z.pool),rfl,?_⟩
    have ty : (method (trade d buy).api).output = .uint := by cases d <;> cases buy <;> rfl
    rw [ty]
    exact encoded buy inSize outSize

end FormalEVM.Liquidity.Job
