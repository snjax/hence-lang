import StaticWorld
import Inputs
import Branches
import Output
import FormalEVM.Proof.LibraryClient

namespace FormalEVM.Bridge.Pure.Client
open Ethereum (State UInt256)
open FormalEVM.EVM FormalEVM.Proof LibraryClient
open FormalEVM.World (Address)
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

inductive Span (code : Bytes) (i : Input) : Frame → Nat → Frame → Prop
  | refl (a) : Span code i a 0 a
  | first {a b c fee rest} (edge : Transition code i a fee b) (positive : 0 < fee)
    (tail : Span code i b rest c) : Span code i a (rest+fee) c

variable {code : Bytes} {i : Input} {a b c : Frame} {s t : State} {cost extra fuel : Nat}

theorem Span.trans (p : Span code i a cost b) (q : Span code i b extra c) :
    Span code i a (cost+extra) c := by
  induction p with
  | refl => simpa using q
  | @first a b d fee rest edge pos tail ih =>
    rw [Nat.add_right_comm]
    exact .first edge pos (ih q)

theorem fail (e : refStep s = .error .OutOfGass) :
    reference s (fuel+1) = .error .OutOfGass := by
  unfold refStep at e
  unfold reference
  rw [Ethereum.EVM.X]
  simp only [e,bind,Except.bind]

theorem resume (e : refStep s = .ok (t,.none)) (env : t.executionEnv = s.executionEnv) :
    reference s (fuel+1) = reference t fuel := by
  unfold refStep at e
  unfold reference
  rw [Ethereum.EVM.X]
  simp only [e,bind,Except.bind]
  rw [←env]

theorem Span.run (p : Span code i a cost b) (ready : Ready code i a s)
    (enough : gas s < fuel) :
    if gas s < cost then reference s fuel = .error .OutOfGass else
      ∃ t n, Ready code i b t ∧ Untouched s t ∧ gas t = gas s-cost ∧
        gas t<n ∧ reference s fuel = reference t n := by
  induction p generalizing s fuel with
  | refl =>
    rw [ite_eq_right (Nat.not_lt_zero _)]
    exact ⟨s,fuel,ready,⟨rfl,rfl,rfl⟩,rfl,enough,rfl⟩
  | @first a b c fee rest edge pos tail ih =>
    obtain ⟨t,step,after,spent,same⟩ := edge s ready
    cases fuel with
    | zero => omega
    | succ n =>
      by_cases low : gas s < fee
      · rw [ite_eq_left low] at step
        rw [ite_eq_left (by omega : gas s < rest+fee)]
        exact fail step
      rw [ite_eq_right low] at step
      rw [resume step same.env]
      have sub := ih after (by omega : gas t < n)
      split
      · rwa [ite_eq_left (by omega : gas t < rest)] at sub
      rw [ite_eq_right (by omega : ¬ gas t < rest)] at sub
      obtain ⟨u,m,valid,h,g,depth,eq⟩ := sub
      exact ⟨u,m,valid,⟨h.accounts.trans same.accounts,h.substate.trans same.substate,
        h.env.trans same.env⟩,by omega,depth,eq⟩

variable {sig : Nat} {addr : Address}

open Ethereum.EVM (D_J D_J_aux N parseInstr)

private def scan (code : Bytes) (pc : Nat) : Option (Nat × Bool) :=
  (code[pc]? >>= parseInstr).map fun op => (N pc op, decide (op = .JUMPDEST))

private inductive Route (code : Bytes) : Nat → Array UInt256 → Array UInt256 → Prop where
  | stop {pc acc} (h : scan code pc = none) : Route code pc acc acc
  | more {pc next acc final} (dst : Bool) (h : scan code pc = some (next,dst))
      (tail : Route code next (if dst then acc.push (UInt256.ofNat pc) else acc) final) :
      Route code pc acc final

private theorem get (code : Bytes) (pc : Nat) :
    (ByteArray.mk code.toArray).get? pc = code[pc]? := by
  unfold ByteArray.get?
  rw [← List.getElem?_toArray]
  split
  next yes =>
    rw [getElem?_pos code.toArray pc (show pc < code.toArray.size from yes)]
    rfl
  next no =>
    rw [getElem?_neg code.toArray pc (show ¬ pc < code.toArray.size from no)]

private theorem Route.found {code : Bytes} {pc : Nat} {acc result : Array UInt256}
    (route : Route code pc acc result) : D_J_aux ⟨code.toArray⟩ pc acc = result := by
  induction route with
  | stop h =>
    simp only [scan,Option.map_eq_none_iff] at h
    rw [D_J_aux]
    split <;> first | rfl | (rename_i hh; rw [get,h] at hh; contradiction)
  | @more pc next acc final dst h tail ih =>
    unfold scan at h
    cases eq : code[pc]? >>= parseInstr with
    | none => rw [eq] at h; contradiction
    | some op =>
      rw [eq] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [D_J_aux]
      rw [←h.1,←h.2] at ih
      simp only [decide_eq_true_eq] at ih
      split
      · rename_i hh; rw [get,eq] at hh; contradiction
      · rename_i x hh; rw [get,eq] at hh; cases hh; exact ih

private theorem jumpList : D_J ⟨(runtime sig addr).toArray⟩ 0 =
    #[UInt256.ofNat 58, UInt256.ofNat 62] := by
  suffices h : Route (runtime sig addr) 0 #[] #[UInt256.ofNat 58, UInt256.ofNat 62] from h.found
  refine .more (next:=2) false rfl ?_
  refine .more (next:=3) false rfl ?_
  refine .more (next:=4) false rfl ?_
  refine .more (next:=5) false rfl ?_
  refine .more (next:=6) false rfl ?_
  refine .more (next:=7) false rfl ?_
  refine .more (next:=8) false rfl ?_
  refine .more (next:=10) false rfl ?_
  refine .more (next:=11) false rfl ?_
  refine .more (next:=16) false rfl ?_
  refine .more (next:=17) false rfl ?_
  refine .more (next:=18) false rfl ?_
  refine .more (next:=20) false rfl ?_
  refine .more (next:=21) false rfl ?_
  refine .more (next:=23) false rfl ?_
  refine .more (next:=24) false rfl ?_
  refine .more (next:=25) false rfl ?_
  refine .more (next:=26) false rfl ?_
  refine .more (next:=28) false rfl ?_
  refine .more (next:=29) false rfl ?_
  refine .more (next:=31) false rfl ?_
  refine .more (next:=32) false rfl ?_
  refine .more (next:=53) false rfl ?_
  refine .more (next:=54) false rfl ?_
  refine .more (next:=55) false rfl ?_
  refine .more (next:=57) false rfl ?_
  refine .more (next:=58) false rfl ?_
  refine .more (next:=59) true rfl ?_
  refine .more (next:=60) false rfl ?_
  refine .more (next:=61) false rfl ?_
  refine .more (next:=62) false rfl ?_
  refine .more (next:=63) true rfl ?_
  refine .more (next:=65) false rfl ?_
  refine .more (next:=66) false rfl ?_
  refine .more (next:=67) false rfl ?_
  exact .stop rfl

theorem shortDest : Destination (runtime sig addr) 58 := by
  refine ⟨by rw [jumps]; decide, ?_⟩
  rw [jumpList]; decide +kernel

theorem goodDest : Destination (runtime sig addr) 62 := by
  refine ⟨by rw [jumps]; decide, ?_⟩
  rw [jumpList]; decide +kernel

end FormalEVM.Bridge.Pure.Client
