import FormalEVM.Stable.Packets
import FormalEVM.Proof.Segments

namespace FormalEVM.Stable.Batch
open EVM
open V1.Prepare (appendWord replaceWord)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

theorem headSeed (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e ⟨358,[],[]⟩ s 22
      ⟨369,[],write 32 0x23b872dd ++ write 32 e.caller⟩ s := by
  refine Storage.first (g := 3) (b := ⟨363,[0x23b872dd],[]⟩) (t := s)
    (Storage.step_next (push4 rfl (by decide +kernel))) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨364,[0,0x23b872dd],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨365,[],write 32 0x23b872dd⟩) (t := s)
    (Storage.step_next (storeWord (n := 0) rfl (by simp) (by decide) (by simpa only [List.nil_append] using appendWord (m := []) (offset := 0) (v := 0x23b872dd) rfl))) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨366,[e.caller],write 32 0x23b872dd⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨368,[32,e.caller],write 32 0x23b872dd⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨369,[],write 32 0x23b872dd ++ write 32 e.caller⟩) (t := s)
    (Storage.step_next (storeWord (n := 32) rfl (by simp) (by decide) (appendWord (by simp)))) (by simp) ?_
  exact .refl _ _

theorem bodySeed (i : Input) (sender pool : Nat) (fits : (Token.arg i 4)*10^12 < modulus) :
    EVM.Path code i ⟨370,[pool],write 32 0x23b872dd ++ write 32 sender⟩ 65
      ⟨529,[30,0,28,100,0,32,404,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩ := by
  refine .first (g := 3) (b := ⟨372,[64,pool],write 32 0x23b872dd ++ write 32 sender⟩)
    rfl (by simp) ?_
  refine .first (g := 6) (b := ⟨373,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    (storeWord (n := 64) rfl (by simp) (by decide) (appendWord (by simp))) (by simp) ?_
  refine .first (g := 3) (b := ⟨375,[4],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨376,[(Token.arg i 4)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨382,[10^12,(Token.arg i 4)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    (push5 rfl (by decide +kernel)) (by simp) ?_
  refine .first (g := 5) (b := ⟨383,[((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    (by change Action.next 5 ⟨383,[((10^12*(Token.arg i 4))%modulus)],_⟩ = _; rw [Nat.mul_comm (10^12),Nat.mod_eq_of_lt fits]) (by simp) ?_
  refine .first (g := 3) (b := ⟨384,[((Token.arg i 4)*10^12),((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨386,[96,((Token.arg i 4)*10^12),((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    rfl (by simp) ?_
  refine .first (g := 6) (b := ⟨387,[((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    (storeWord (n := 96) rfl (by simp) (by decide) (appendWord (by simp))) (by simp) ?_
  refine .first (g := 3) (b := ⟨390,[404,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨392,[32,404,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨393,[0,32,404,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨395,[100,0,32,404,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨397,[28,100,0,32,404,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨398,[0,28,100,0,32,404,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨400,[30,0,28,100,0,32,404,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨403,[529,30,0,28,100,0,32,404,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    rfl (by simp) ?_
  refine .first (g := 8) (b := ⟨529,[30,0,28,100,0,32,404,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    (enter rfl) (by simp) ?_
  exact .refl _

theorem bodyB (i : Input) (sender pool : Nat) :
    EVM.Path code i ⟨404,[((Token.arg i 4)*10^12)],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩ 51
      ⟨529,[40,0,28,100,0,32,435,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩ := by
  refine .first (g := 1) (b := ⟨405,[((Token.arg i 4)*10^12)],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨410,[0x23b872dd,((Token.arg i 4)*10^12)],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    (push4 rfl (by decide +kernel)) (by simp) ?_
  refine .first (g := 2) (b := ⟨411,[0,0x23b872dd,((Token.arg i 4)*10^12)],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨412,[((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    (storePaid rfl (by simp) (replaceWord ([]) (write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)) 1 (by simp) (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine .first (g := 3) (b := ⟨414,[4,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨415,[(Token.arg i 4),((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨417,[96,(Token.arg i 4),((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 ((Token.arg i 4)*10^12)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨418,[((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    (storePaid rfl (by simp) (replaceWord (write 32 0x23b872dd ++ write 32 sender ++ write 32 pool) ([]) ((Token.arg i 4)*10^12) (by simp) (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine .first (g := 3) (b := ⟨421,[435,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨423,[32,435,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨424,[0,32,435,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨426,[100,0,32,435,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨428,[28,100,0,32,435,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨429,[0,28,100,0,32,435,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨431,[40,0,28,100,0,32,435,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨434,[529,40,0,28,100,0,32,435,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 8) (b := ⟨529,[40,0,28,100,0,32,435,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    (enter rfl) (by simp) ?_
  exact .refl _

theorem bodyC (i : Input) (sender pool : Nat) :
    EVM.Path code i ⟨435,[((Token.arg i 4)*10^12)],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩ 39
      ⟨529,[50,0,28,100,0,32,460,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩ := by
  refine .first (g := 1) (b := ⟨436,[((Token.arg i 4)*10^12)],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨441,[0x23b872dd,((Token.arg i 4)*10^12)],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    (push4 rfl (by decide +kernel)) (by simp) ?_
  refine .first (g := 2) (b := ⟨442,[0,0x23b872dd,((Token.arg i 4)*10^12)],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨443,[((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    (storePaid rfl (by simp) (replaceWord ([]) (write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)) 1 (by simp) (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine .first (g := 3) (b := ⟨446,[460,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨448,[32,460,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨449,[0,32,460,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨451,[100,0,32,460,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨453,[28,100,0,32,460,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨454,[0,28,100,0,32,460,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨456,[50,0,28,100,0,32,460,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨459,[529,50,0,28,100,0,32,460,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    rfl (by simp) ?_
  refine .first (g := 8) (b := ⟨529,[50,0,28,100,0,32,460,((Token.arg i 4)*10^12)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4)⟩)
    (enter rfl) (by simp) ?_
  exact .refl _

end FormalEVM.Stable.Batch
