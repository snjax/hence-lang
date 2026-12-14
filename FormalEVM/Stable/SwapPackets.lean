import FormalEVM.Stable.Packets
import FormalEVM.Proof.Segments

namespace FormalEVM.Stable.Batch
open EVM
open V1.Prepare (appendWord replaceWord)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

theorem headSwap (i : Input) (e : Storage.Env) (s : Storage.State) (m : Bytes) (size : 384 ≤ m.length) :
    Storage.Plain code i e ⟨1130,[],m⟩ s 16
      ⟨1141,[],write 32 0x23b872dd ++ write 32 e.caller ++ m.drop 64⟩ s := by
  refine Storage.first (g := 3) (b := ⟨1135,[0x23b872dd],m⟩) (t := s)
    (Storage.step_next (push4 rfl (by decide +kernel))) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨1136,[0,0x23b872dd],m⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨1137,[],write 32 0x23b872dd ++ m.drop 32⟩) (t := s)
    (Storage.step_next (storePaid rfl (by omega) (by simpa only [List.drop_zero,List.nil_append] using putPrefix (x := 0x23b872dd) (left := []) (off := 0) rfl (show 0+32 ≤ m.length by omega)))) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨1138,[e.caller],write 32 0x23b872dd ++ m.drop 32⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨1140,[32,e.caller],write 32 0x23b872dd ++ m.drop 32⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨1141,[],write 32 0x23b872dd ++ write 32 e.caller ++ m.drop 64⟩) (t := s)
    (Storage.step_next (storePaid rfl (by simp; omega) (putPrefix (by simp) (by omega)))) (by simp) ?_
  exact .refl _ _

theorem bodySwap (i : Input) (sender pool asset : Nat) (m : Bytes)
    (size : 384 ≤ m.length) (hin : read 32 (m.drop 128) = asset) :
    EVM.Path code i ⟨1142,[pool],write 32 0x23b872dd ++ write 32 sender ++ m.drop 64⟩ 51
      ⟨529,[asset,0,28,100,0,32,1169],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩ := by
  refine .first (g := 3) (b := ⟨1144,[64,pool],write 32 0x23b872dd ++ write 32 sender ++ m.drop 64⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1145,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ m.drop 96⟩)
    (storePaid rfl (by simp; omega) (putPrefix (by simp) (by omega))) (by simp) ?_
  refine .first (g := 3) (b := ⟨1147,[4],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ m.drop 96⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1148,[(Token.arg i 4)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ m.drop 96⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1150,[96,(Token.arg i 4)],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ m.drop 96⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1151,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (storePaid rfl (by simp; omega) (putPrefix (by simp) (by omega))) (by simp) ?_
  refine .first (g := 3) (b := ⟨1154,[1169],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1156,[32,1169],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨1157,[0,32,1169],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1159,[100,0,32,1169],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1161,[28,100,0,32,1169],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨1162,[0,28,100,0,32,1169],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1164,[128,0,28,100,0,32,1169],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1165,[asset,0,28,100,0,32,1169],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (loadPaid rfl (by simp; omega) (by rw [tail (by simp) (by decide)]; exact hin)) (by simp) ?_
  refine .first (g := 3) (b := ⟨1168,[529,asset,0,28,100,0,32,1169],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 8) (b := ⟨529,[asset,0,28,100,0,32,1169],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (enter rfl) (by simp) ?_
  exact .refl _

theorem bodyPay (i : Input) (sender pool asset dy : Nat) (m : Bytes)
    (size : 384 ≤ m.length) (hout : read 32 (m.drop 160) = asset)
    (hdy : read 32 (m.drop 288) = dy) :
    EVM.Path code i ⟨1169,[],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩ 54
      ⟨529,[asset,0,28,68,0,32,1202],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩ := by
  refine .first (g := 1) (b := ⟨1170,[],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1175,[0xa9059cbb],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (push4 rfl (by decide +kernel)) (by simp) ?_
  refine .first (g := 2) (b := ⟨1176,[0,0xa9059cbb],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1177,[],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (storePaid rfl (by simp) (replaceWord ([]) (write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128) 1 (by simp) (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine .first (g := 3) (b := ⟨1180,[288],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1181,[dy],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (loadPaid rfl (by simp; omega) (by rw [tail (by simp) (by decide)]; exact hdy)) (by simp) ?_
  refine .first (g := 3) (b := ⟨1183,[64,dy],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1184,[],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (storePaid rfl (by simp; omega) (replaceWord (write 32 0xa9059cbb ++ write 32 sender) (write 32 (Token.arg i 4) ++ m.drop 128) pool (by simp) (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine .first (g := 3) (b := ⟨1187,[1202],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1189,[32,1202],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨1190,[0,32,1202],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1192,[68,0,32,1202],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1194,[28,68,0,32,1202],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨1195,[0,28,68,0,32,1202],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1197,[160,0,28,68,0,32,1202],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨1198,[asset,0,28,68,0,32,1202],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (loadPaid rfl (by simp; omega) (by rw [tail (by simp) (by decide)]; exact hout)) (by simp) ?_
  refine .first (g := 3) (b := ⟨1201,[529,asset,0,28,68,0,32,1202],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    rfl (by simp) ?_
  refine .first (g := 8) (b := ⟨529,[asset,0,28,68,0,32,1202],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 (Token.arg i 4) ++ m.drop 128⟩)
    (enter rfl) (by simp) ?_
  exact .refl _

end FormalEVM.Stable.Batch
