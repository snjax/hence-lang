import Span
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
