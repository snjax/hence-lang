import FormalEVM.Market.Token.Memory
import FormalEVM.Market.Code
import FormalEVM.Proof.Blocks
import FormalEVM.Proof.Steps
import FormalEVM.IR.Dispatch

namespace FormalEVM.Market.Token
open EVM World.Execution.Transfer Memory
set_option maxRecDepth 48000
set_option maxHeartbeats 3000000

variable {i : Input} {e : Storage.Env} {s : Storage.State} {xs : List Nat} {m : Bytes}

theorem payout (to : World.Address) (n : Nat) (len : m.length = 64) (wide : xs.length ≤ 1017) :
    Storage.Plain code i e ⟨1369,n::to.val::xs,m⟩ s 49
      ⟨1422,68::0::32::xs,(Request.transfer to n).bytes⟩ s := by
  let h := header payoutId m
  let buf := staged m payoutId 32 n
  let final := (Request.transfer to n).bytes
  refine Storage.first (g := 1) (b := ⟨1370,n::to.val::xs,m⟩) (t := s) rfl (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1375,payoutId::n::to.val::xs,m⟩) (t := s) (Storage.step_next (Proof.Steps.push4 rfl (by decide +kernel))) (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1377,224::payoutId::n::to.val::xs,m⟩) (t := s) (Storage.step_next (Proof.Steps.push1 rfl (by decide +kernel))) (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1378,(payoutId <<< 224)::n::to.val::xs,m⟩) (t := s) rfl (by simp <;> omega) ?_
  refine Storage.first (g := 2) (b := ⟨1379,0::(payoutId <<< 224)::n::to.val::xs,m⟩) (t := s) rfl (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1380,n::to.val::xs,h⟩) (t := s)
    (Storage.mstore (n := 64) rfl len (by decide) (header_ok payoutId (by rfl))) (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1382,36::n::to.val::xs,h⟩) (t := s) (Storage.step_next (Proof.Steps.push1 rfl (by decide +kernel))) (by simp <;> omega) ?_
  refine Storage.first (g := 6) (b := ⟨1383,to.val::xs,buf⟩) (t := s)
    (Storage.mstore (n := 64) rfl (header_length _ len) (by decide)
      (Memory.amount (n:=32) len (by decide) payoutId n)) (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1385,4::to.val::xs,buf⟩) (t := s) (Storage.step_next (Proof.Steps.push1 rfl (by decide +kernel))) (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1386,xs,final⟩) (t := s)
    (Storage.mstore (n := 68) rfl (staged_length ..) (by decide) (finishPayout m to.val n)) (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1388,32::xs,final⟩) (t := s) (Storage.step_next (Proof.Steps.push1 rfl (by decide +kernel))) (by simp <;> omega) ?_
  refine Storage.first (g := 2) (b := ⟨1389,0::32::xs,final⟩) (t := s) rfl (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1391,68::0::32::xs,final⟩) (t := s) (Storage.step_next (Proof.Steps.push1 rfl (by decide +kernel))) (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1394,1422::68::0::32::xs,final⟩) (t := s) (Storage.step_next (IR.Region.push2 rfl (by decide +kernel))) (by simp <;> omega) ?_
  refine Storage.first (g := 8) (b := ⟨1422,68::0::32::xs,final⟩) (t := s)
    (Storage.jump rfl (by rw [destinations];decide)) (by simp <;> omega) ?_
  exact .refl _ _

theorem collectHead (n : Nat) (len : m.length = 64) (wide : xs.length ≤ 1017) :
    Storage.Plain code i e ⟨1395,n::xs,m⟩ s 35 ⟨1413,xs,middle m e.caller n⟩ s := by
  let h := header collectId m
  let buf := staged m collectId 64 n
  refine Storage.first (g := 1) (b := ⟨1396,n::xs,m⟩) (t := s) rfl (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1401,collectId::n::xs,m⟩) (t := s) (Storage.step_next (Proof.Steps.push4 rfl (by decide +kernel))) (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1403,224::collectId::n::xs,m⟩) (t := s) (Storage.step_next (Proof.Steps.push1 rfl (by decide +kernel))) (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1404,(collectId <<< 224)::n::xs,m⟩) (t := s) rfl (by simp <;> omega) ?_
  refine Storage.first (g := 2) (b := ⟨1405,0::(collectId <<< 224)::n::xs,m⟩) (t := s) rfl (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1406,n::xs,h⟩) (t := s)
    (Storage.mstore (n := 64) rfl len (by decide) (header_ok collectId (by rfl))) (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1408,68::n::xs,h⟩) (t := s) (Storage.step_next (Proof.Steps.push1 rfl (by decide +kernel))) (by simp <;> omega) ?_
  refine Storage.first (g := 9) (b := ⟨1409,xs,buf⟩) (t := s)
    (Storage.mstore (n := 64) rfl (header_length _ len) (by decide)
      (Memory.amount (n:=64) len (by decide) collectId n)) (by simp <;> omega) ?_
  refine Storage.first (g := 2) (b := ⟨1410,e.caller::xs,buf⟩) (t := s) rfl (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1412,4::e.caller::xs,buf⟩) (t := s) (Storage.step_next (Proof.Steps.push1 rfl (by decide +kernel))) (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1413,xs,middle m e.caller n⟩) (t := s)
    (Storage.mstore (n := 100) rfl (staged_length ..) (by decide) (putSender m e.caller n)) (by simp <;> omega) ?_
  exact .refl _ _

theorem collectTail (src dst : World.Address) (n : Nat) (wide : xs.length ≤ 1017) :
    Storage.Plain code i e ⟨1414,dst.val::xs,middle m src.val n⟩ s 14
      ⟨1422,100::0::32::xs,(Request.transferFrom src dst n).bytes⟩ s := by
  let final := (Request.transferFrom src dst n).bytes
  refine Storage.first (g := 3) (b := ⟨1416,36::dst.val::xs,middle m src.val n⟩) (t := s) (Storage.step_next (Proof.Steps.push1 rfl (by decide +kernel))) (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1417,xs,final⟩) (t := s)
    (Storage.mstore (n := 100) rfl (middle_length ..) (by decide)
      (finishCollect m src.val dst.val n)) (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1419,32::xs,final⟩) (t := s) (Storage.step_next (Proof.Steps.push1 rfl (by decide +kernel))) (by simp <;> omega) ?_
  refine Storage.first (g := 2) (b := ⟨1420,0::32::xs,final⟩) (t := s) rfl (by simp <;> omega) ?_
  refine Storage.first (g := 3) (b := ⟨1422,100::0::32::xs,final⟩) (t := s) (Storage.step_next (Proof.Steps.push1 rfl (by decide +kernel))) (by simp <;> omega) ?_
  exact .refl _ _

theorem perform (r : Request) (wide : xs.length ≤ 1017) :
    Storage.Plain code i e ⟨1422,r.size::0::32::xs,r.bytes⟩ s (7 + Storage.sloadCost (s.warm 0))
      ⟨1427,s.current 0::0::0::r.size::0::32::xs,r.bytes⟩ (s.touch 0) := by
  refine Storage.join (b := ⟨1426,0::0::0::r.size::0::32::xs,r.bytes⟩) (t := s) ?_
    (IR.Region.load rfl (by simp <;> omega))
  refine Storage.first (g := 1) (b := ⟨1423,r.size::0::32::xs,r.bytes⟩) (t := s) rfl (by simp <;> omega) ?_
  refine Storage.first (g := 2) (b := ⟨1424,0::r.size::0::32::xs,r.bytes⟩) (t := s) rfl (by simp <;> omega) ?_
  refine Storage.first (g := 2) (b := ⟨1425,0::0::r.size::0::32::xs,r.bytes⟩) (t := s) rfl (by simp <;> omega) ?_
  refine Storage.first (g := 2) (b := ⟨1426,0::0::0::r.size::0::32::xs,r.bytes⟩) (t := s) rfl (by simp <;> omega) ?_
  exact .refl _ _

end FormalEVM.Market.Token
