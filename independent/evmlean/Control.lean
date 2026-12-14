import Stateful
import Inputs

open private FormalEVM.Bridge.Pure.alignedRead from Inputs
open private FormalEVM.Bridge.Pure.accepts FormalEVM.Bridge.Pure.test from Branches

namespace FormalEVM.Bridge.Slots
open Ethereum (State UInt256 Account)
open FormalEVM.EVM

variable {s t : State} {code m : Bytes} {i : Input} {pc fee dest : Nat}
  {stack next : List Nat} {st : Storage.State} {op : UInt8} {arity : Nat}


theorem pass (ready : Ready code i pc stack m s) (h : Mirror s st)
    (step : Storage.step code i (env s) ⟨pc,stack,m⟩ st =
      .next fee 0 ⟨dest,next,m⟩ st) (pos : 0 < fee) (len : next.length ≤ 1024)
    (external : refStep s = if gas s < fee then .error .OutOfGass else .ok (t,.none))
    (whereAt : t.machineState.pc.toNat = dest)
    (args : t.machineState.stack.map UInt256.toNat = next)
    (mem : t.machineState.memory = s.machineState.memory)
    (active : t.machineState.activeWords = s.machineState.activeWords)
    (spent : gas t = gas s - fee) (same : Pure.Untouched s t)
    (tail : Complete code i dest next) : Move s st code i pc stack m := by
  refine ⟨fee,0,false,dest,next,m,t,st,pos,len,step,?_,
    ⟨?_,?_,whereAt,args,?_,?_,ready.size,ready.bound,ready.limit⟩,spent,
    .same same,h.same same,tail⟩
  · simpa only [Bool.false_eq_true, Nat.not_lt_zero,↓reduceIte]
  · unfold image; rw [same.env]; exact ready.installed
  · unfold Pure.input; rw [same.env]; exact ready.args
  · rw [mem]; exact ready.contents
  · rw [active]; exact ready.active

theorem viaAgreement (ready : Ready code i pc stack m s) (h : Mirror s st)
    (hit : code[pc]? = some op)
    (edge : ∀ mem, step code i ⟨pc,stack,mem⟩ = .next fee ⟨pc+1,next,mem⟩)
    (bounds : 0 < fee ∧ next.length ≤ 1024)
    (agree : ∃ g args, Agree s i g args)
    (tail : Complete code i (pc+1) next) : Move s st code i pc stack m := by
  obtain ⟨g,args,actual,external⟩ := agree
  unfold frame at actual
  rw [ready.installed,ready.pos,ready.stackEq,edge] at actual
  obtain ⟨rfl,cpu⟩ := Action.next.inj actual
  obtain ⟨_,rfl,_⟩ := Frame.mk.inj cpu
  have height : ¬args.length > 1024 := by simpa using bounds.2
  rw [ite_eq_right height] at external
  refine pass ready h (Storage.step_next (edge m)) bounds.1 bounds.2 external ?_ rfl rfl rfl
    (Ethereum.Sat256.subNat_toNat _ _) ⟨rfl,rfl,rfl⟩ tail
  simp only [advance,Word.add,show (⟨1⟩ : UInt256).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (ready.small hit)]; rw [ready.pos]

theorem simple (ok : Supported op arity) (hit : code[pc]? = some op)
    (args : arity ≤ stack.length)
    (edge : ∀ mem, step code i ⟨pc,stack,mem⟩ = .next fee ⟨pc+1,next,mem⟩)
    (bounds : 0 < fee ∧ next.length ≤ 1024) (tail : Complete code i (pc+1) next) :
    Complete code i pc stack := by
  apply proceed
  intro m s st ready h
  exact viaAgreement ready h hit edge bounds (aligned s i ⟨op,arity,ok,ready.hit hit,by
    unfold frame; rw [ready.stackEq]; exact args⟩) tail

theorem context (ok : Pure.Reads op arity) (hit : code[pc]? = some op)
    (args : arity ≤ stack.length)
    (edge : ∀ mem, step code i ⟨pc,stack,mem⟩ = .next fee ⟨pc+1,next,mem⟩)
    (bounds : 0 < fee ∧ next.length ≤ 1024) (tail : Complete code i (pc+1) next) :
    Complete code i pc stack := by
  apply proceed
  intro m s st ready h
  have agree := FormalEVM.Bridge.Pure.alignedRead ok (ready.hit hit)
    (by unfold frame; rw [ready.stackEq]; exact args)
    (by rw [ready.args]; exact ready.bound) (by rw [ready.installed]; exact ready.size)
  rw [ready.args] at agree
  exact viaAgreement ready h hit edge bounds agree tail

theorem caller (hit : code[pc]? = some 0x33) (height : stack.length+1 ≤ 1024)
    (tail : ∀ sender, Complete code i (pc+1) (sender::stack)) : Complete code i pc stack := by
  apply proceed
  intro m s st ready h
  let x := UInt256.ofNat s.executionEnv.source.val
  have hfit : x.toNat = (env s).caller := UInt256.toNat_ofNat_of_lt
    (lt_trans s.executionEnv.source.isLt (by decide : Ethereum.AccountAddress.size < UInt256.size))
  let t := advance s 2 (x::s.machineState.stack)
  refine pass (t:=t) ready h (fee:=2) (next:=(env s).caller::stack) ?_ (by decide) height
    ?_ ?_ ?_ rfl rfl (Ethereum.Sat256.subNat_toNat _ _) ⟨rfl,rfl,rfl⟩ (tail _)
  · unfold Storage.step step; rw [hit]; rfl
  · rw [refStep,Ethereum.EVM.step_caller s (by unfold Ethereum.EVM.decode; rw [lookup (ready.hit hit)]; rfl)]
    have len : ¬s.machineState.stack.length - 0 + 1 > 1024 := by
      rw [← ready.stackEq,List.length_map] at height; omega
    rw [ite_eq_right len]; rfl
  · simp only [t,advance,Word.add,show (⟨1⟩ : UInt256).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (ready.small hit)]; rw [ready.pos]
  · simp only [t,advance,List.map_cons,hfit,ready.stackEq]

theorem push (byte : UInt8) (p : Ethereum.Operation.POp) (n : Nat)
    (hit : code[pc]? = some byte) (parse : Ethereum.EVM.parseInstr byte = some (.Push p))
    (arg : Ethereum.EVM.argOnNBytesOfInstr (.Push p) = n)
    (nz : p ≠ .PUSH0) (len : 0 < n ∧ n ≤ 32) (fits : pc+1+n ≤ code.length)
    (edge : ∀ mem, step code i ⟨pc,stack,mem⟩ =
      .next 3 ⟨pc+1+n,FormalEVM.EVM.read n (code.drop (pc+1))::stack,mem⟩)
    (height : stack.length+1 ≤ 1024)
    (tail : Complete code i (pc+1+n) (FormalEVM.EVM.read n (code.drop (pc+1))::stack)) :
    Complete code i pc stack := by
  apply proceed
  intro m s st ready h
  let x := Ethereum.uInt256OfByteArray (s.executionEnv.code.readWithPadding (pc+1) n)
  have decode : Ethereum.EVM.decode s.executionEnv.code s.machineState.pc =
      some (.Push p,.some (x,n)) := by
    unfold Ethereum.EVM.decode
    rw [lookup (ready.hit hit)]
    simp only [bind,Option.bind,parse,arg,ready.pos,beq_eq_false_iff_ne.mpr (Nat.ne_of_gt len.1)]
    rfl
  have word : x.toNat = FormalEVM.EVM.read n (code.drop (pc+1)) := by
    rw [← ready.installed]; exact Pure.decoded len.2 (Pure.padded _ _ _)
  let t := {advance s 3 (x::s.machineState.stack) with
    machineState.pc := s.machineState.pc + UInt256.ofNat (n+1)}
  refine pass (t:=t) ready h (Storage.step_next (edge m)) (by decide) height
    ?_ ?_ ?_ rfl rfl (Ethereum.Sat256.subNat_toNat _ _) ⟨rfl,rfl,rfl⟩ tail
  · rw [refStep,Ethereum.EVM.step_push s p x n nz decode]
    have small : ¬ s.machineState.stack.length - 0 + 1 > 1024 := by
      rw [← ready.stackEq,List.length_map] at height; omega
    rw [ite_eq_right small]; rfl
  · have small : pc+(n+1) < modulus := by
      rw [Nat.add_comm n, ← Nat.add_assoc]; exact lt_of_le_of_lt fits ready.size
    have lim : n+1 < UInt256.size := by
      have : 33 < UInt256.size := by decide
      omega
    simp only [t,Word.add,ready.pos,UInt256.toNat_ofNat_of_lt lim,Nat.mod_eq_of_lt small]
    rw [Nat.add_comm n, ← Nat.add_assoc]
  · simp only [t,advance,List.map_cons,word,ready.stackEq]

theorem branch {c : Nat} (hit : code[pc]? = some 0x57) (valid : Pure.Destination code dest)
    (height : stack.length ≤ 1024)
    (fall : Complete code i (pc+1) stack) (taken : Complete code i dest stack) :
    Complete code i pc (dest::c::stack) := by
  apply proceed
  intro m s st ready h
  obtain ⟨x,u,hx,addr,u⟩ := Pure.map_cons ready.stackEq
  obtain ⟨y,t,hy,cond,rest⟩ := Pure.map_cons u
  rw [hy] at hx
  let out := {advance s 10 t with machineState.pc :=
    if y != (⟨0⟩ : UInt256) then x else s.machineState.pc + (⟨1⟩ : UInt256)}
  refine pass (t:=out) (fee:=10) (dest:=if c = 0 then pc+1 else dest) ready h
    (Storage.step_next ?_) (by decide) height ?_ ?_ rest rfl rfl
    (Ethereum.Sat256.subNat_toNat _ _) ⟨rfl,rfl,rfl⟩ (by split <;> assumption)
  · unfold step; rw [hit]
    change (if c = 0 then Action.next 10 ⟨pc+1,stack,m⟩ else
      if dest ∈ jumpdests code then .next 10 ⟨dest,stack,m⟩ else .exception) = _
    rw [ite_eq_left valid.valid]; split <;> rfl
  · rw [refStep,Ethereum.EVM.step_jumpi s (by unfold Ethereum.EVM.decode; rw [lookup (ready.hit hit)]; rfl),hx]
    have len : ¬ (x::y::t).length - 2 + 0 > 1024 := by
      rw [← rest, List.length_map] at height; simp only [List.length_cons]; omega
    dsimp only
    rw [ite_eq_right (not_and.mpr (fun _ hn => hn (FormalEVM.Bridge.Pure.accepts ready.installed valid addr))),
      ite_eq_right len]
    rfl
  · simp only [out,FormalEVM.Bridge.Pure.test,cond]
    by_cases zero : c = 0
    · rw [ite_eq_left zero,ite_eq_right (not_not.mpr zero),Word.add,
        show (⟨1⟩ : UInt256).toNat = 1 from rfl,Nat.mod_eq_of_lt (ready.small hit)]; rw [ready.pos]
    · rw [ite_eq_right zero,ite_eq_left zero,addr]

theorem jump (hit : code[pc]? = some 0x56) (valid : Pure.Destination code dest)
    (height : stack.length ≤ 1024)
    (taken : Complete code i dest stack) : Complete code i pc (dest::stack) := by
  apply proceed
  intro m s st ready h
  obtain ⟨x,t,hx,addr,rest⟩ := Pure.map_cons ready.stackEq
  let out := {advance s 8 t with machineState.pc := x}
  refine pass (t:=out) (fee:=8) ready h (Storage.step_next ?_) (by decide) height
    ?_ addr rest rfl rfl (Ethereum.Sat256.subNat_toNat _ _) ⟨rfl,rfl,rfl⟩ taken
  · unfold step; rw [hit]
    change (if dest ∈ jumpdests code then Action.next 8 ⟨dest,stack,m⟩ else .exception) = _
    exact ite_eq_left valid.valid
  · rw [refStep,Ethereum.EVM.step_jump s (by unfold Ethereum.EVM.decode; rw [lookup (ready.hit hit)]; rfl),hx]
    have len : ¬ (x::t).length - 1 + 0 > 1024 := by
      rw [← rest, List.length_map] at height; simp only [List.length_cons]; omega
    dsimp only
    rw [ite_eq_right (not_not.mpr (FormalEVM.Bridge.Pure.accepts ready.installed valid addr)),ite_eq_right len]
    rfl

end FormalEVM.Bridge.Slots
