import FormalEVM.Stable.Packets
import FormalEVM.Proof.Segments

namespace FormalEVM.Stable.Batch
open EVM
open V1.Prepare (appendWord replaceWord)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

theorem headSwap (i : Input) (e : Storage.Env) (s : Storage.State) (m : Bytes) (size : 384 ≤ m.length) :
    Storage.Plain code i e ⟨1134,[],m⟩ s 16
      ⟨1145,[],write 32 0x23b872dd ++ write 32 e.caller ++ m.drop 64⟩ s := by
  refine Storage.first (g := 3) (b := ⟨1139,[0x23b872dd],m⟩) (t := s)
    (Storage.step_next (push4 rfl (by decide +kernel))) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨1140,[0,0x23b872dd],m⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨1141,[],write 32 0x23b872dd ++ m.drop 32⟩) (t := s)
    (Storage.step_next (storePaid rfl (by omega) (by simpa only [List.drop_zero,List.nil_append] using putPrefix (x := 0x23b872dd) (left := []) (off := 0) rfl (show 0+32 ≤ m.length by omega)))) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨1142,[e.caller],write 32 0x23b872dd ++ m.drop 32⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨1144,[32,e.caller],write 32 0x23b872dd ++ m.drop 32⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨1145,[],write 32 0x23b872dd ++ write 32 e.caller ++ m.drop 64⟩) (t := s)
    (Storage.step_next (storePaid rfl (by simp; omega) (putPrefix (by simp) (by omega)))) (by simp) ?_
  exact .refl _ _

theorem bodySwap (i : Input) (sender pool asset : Nat) (m : Bytes)
    (size : 384 ≤ m.length) (hin : read 32 (m.drop 128) = asset) :
    EVM.Path code i ⟨1146,[pool],write 32 0x23b872dd ++ write 32 sender ++ m.drop 64⟩ 51
      ⟨529,[asset,0,28,100,0,32,1173],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩ := by
  refine .first (g := 3) (b := ⟨1148,[64,pool],write 32 0x23b872dd ++ write 32 sender ++ m.drop 64⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1149,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ m.drop 96⟩)
    (storePaid rfl (by simp; omega) (putPrefix (by simp) (by omega))) (by simp) ?_
  refine .first (g := 3) (b := ⟨1151,[4],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ m.drop 96⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1152,[(Token.arg i 4)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ m.drop 96⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1154,[96,(Token.arg i 4)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ m.drop 96⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1155,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (storePaid rfl (by simp; omega) (putPrefix (by simp) (by omega))) (by simp) ?_
  refine .first (g := 3) (b := ⟨1158,[1173],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1160,[32,1173],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨1161,[0,32,1173],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1163,[100,0,32,1173],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1165,[28,100,0,32,1173],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨1166,[0,28,100,0,32,1173],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1168,[128,0,28,100,0,32,1173],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1169,[asset,0,28,100,0,32,1173],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (loadPaid rfl (by simp; omega) (by rw [tail (by simp) (by decide)]; exact hin)) (by simp) ?_
  refine .first (g := 3) (b := ⟨1172,[529,asset,0,28,100,0,32,1173],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 8) (b := ⟨529,[asset,0,28,100,0,32,1173],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (enter rfl) (by simp) ?_
  exact .refl _

theorem bodyPay (i : Input) (sender pool asset dy : Nat) (m : Bytes)
    (size : 384 ≤ m.length) (hout : read 32 (m.drop 160) = asset)
    (hdy : read 32 (m.drop 288) = dy) :
    EVM.Path code i ⟨1173,[],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩ 54
      ⟨529,[asset,0,28,68,0,32,1206],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩ := by
  refine .first (g := 1) (b := ⟨1174,[],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1179,[0xa9059cbb],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (push4 rfl (by decide +kernel)) (by simp) ?_
  refine .first (g := 2) (b := ⟨1180,[0,0xa9059cbb],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1181,[],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (storePaid rfl (by simp) (replaceWord ([]) (write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128) 1 (by simp) (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine .first (g := 3) (b := ⟨1184,[288],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1185,[dy],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (loadPaid rfl (by simp; omega) (by rw [tail (by simp) (by decide)]; exact hdy)) (by simp) ?_
  refine .first (g := 3) (b := ⟨1187,[64,dy],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1188,[],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (storePaid rfl (by simp; omega) (replaceWord (write 32 0xa9059cbb ++ write 32 sender) (write 32 (Token.arg i 4) ++ m.drop 128) pool (by simp) (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine .first (g := 3) (b := ⟨1191,[1206],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1193,[32,1206],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨1194,[0,32,1206],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1196,[68,0,32,1206],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1198,[28,68,0,32,1206],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨1199,[0,28,68,0,32,1206],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1201,[160,0,28,68,0,32,1206],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1202,[asset,0,28,68,0,32,1206],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (loadPaid rfl (by simp; omega) (by rw [tail (by simp) (by decide)]; exact hout)) (by simp) ?_
  refine .first (g := 3) (b := ⟨1205,[529,asset,0,28,68,0,32,1206],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 8) (b := ⟨529,[asset,0,28,68,0,32,1206],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (enter rfl) (by simp) ?_
  exact .refl _

end FormalEVM.Stable.Batch
