import FormalEVM.V1.Memory
import FormalEVM.Proof.Segments

namespace FormalEVM.V1.Prepare
open EVM
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem initSeed (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e ⟨299,[],[]⟩ s 22
      ⟨310,[],write 32 0x23b872dd ++ write 32 e.caller⟩ s := by
  refine Storage.first (g := 3) (b := ⟨304,[0x23b872dd],[]⟩) (t := s)
    (Storage.step_next (push4 rfl (by decide +kernel))) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨305,[0,0x23b872dd],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨306,[],write 32 0x23b872dd⟩) (t := s)
    (Storage.step_next (store (n := 0) rfl rfl (by decide) (by simpa only [List.nil_append] using appendWord (m := []) (offset := 0) (v := 0x23b872dd) rfl))) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨307,[e.caller],write 32 0x23b872dd⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨309,[32,e.caller],write 32 0x23b872dd⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨310,[],write 32 0x23b872dd ++ write 32 e.caller⟩) (t := s)
    (Storage.step_next (store (n := 32) rfl (by simp) (by decide) (appendWord (by simp)))) (by simp) ?_
  exact .refl _ _

theorem initTrade (i : Input) (e : Storage.Env) (s : Storage.State) (dx dy x y asset mode : Nat) :
    Storage.Plain code i e ⟨601,[dx,dy,x,y,asset,mode],[]⟩ s 22
      ⟨612,[dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 e.caller⟩ s := by
  refine Storage.first (g := 3) (b := ⟨606,[0x23b872dd,dx,dy,x,y,asset,mode],[]⟩) (t := s)
    (Storage.step_next (push4 rfl (by decide +kernel))) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨607,[0,0x23b872dd,dx,dy,x,y,asset,mode],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨608,[dx,dy,x,y,asset,mode],write 32 0x23b872dd⟩) (t := s)
    (Storage.step_next (store (n := 0) rfl rfl (by decide) (by simpa only [List.nil_append] using appendWord (m := []) (offset := 0) (v := 0x23b872dd) rfl))) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨609,[e.caller,dx,dy,x,y,asset,mode],write 32 0x23b872dd⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨611,[32,e.caller,dx,dy,x,y,asset,mode],write 32 0x23b872dd⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨612,[dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 e.caller⟩) (t := s)
    (Storage.step_next (store (n := 32) rfl (by simp) (by decide) (appendWord (by simp)))) (by simp) ?_
  exact .refl _ _

theorem bodySeed (i : Input) (sender pool : Nat) :
    EVM.Path code i ⟨311,[pool],write 32 0x23b872dd ++ write 32 sender⟩ 40
      ⟨330,[30,0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩ := by
  refine .first (g := 3) (b := ⟨313,[64,pool],write 32 0x23b872dd ++ write 32 sender⟩)
    rfl (by simp) ?_
  refine .first (g := 6) (b := ⟨314,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    (store (n := 64) rfl (by simp) (by decide) (appendWord (by simp))) (by simp) ?_
  refine .first (g := 3) (b := ⟨316,[4],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨317,[(EVM.read 32 (i.data.drop 4))],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨319,[96,(EVM.read 32 (i.data.drop 4))],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    rfl (by simp) ?_
  refine .first (g := 6) (b := ⟨320,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    (store (n := 96) rfl (by simp) (by decide) (appendWord (by simp))) (by simp) ?_
  refine .first (g := 3) (b := ⟨322,[32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨323,[0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨325,[100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨327,[28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨328,[0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨330,[30,0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    rfl (by simp) ?_
  exact .refl _

theorem bodyTrade (i : Input) (sender pool dx dy x y asset mode : Nat) :
    EVM.Path code i ⟨613,[pool,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender⟩ 37
      ⟨629,[asset,0,28,100,0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩ := by
  refine .first (g := 3) (b := ⟨615,[64,pool,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender⟩)
    rfl (by simp) ?_
  refine .first (g := 6) (b := ⟨616,[dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    (store (n := 64) rfl (by simp) (by decide) (appendWord (by simp))) (by simp) ?_
  refine .first (g := 3) (b := ⟨617,[dx,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨619,[96,dx,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    rfl (by simp) ?_
  refine .first (g := 6) (b := ⟨620,[dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (store (n := 96) rfl (by simp) (by decide) (appendWord (by simp))) (by simp) ?_
  refine .first (g := 3) (b := ⟨622,[32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨623,[0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨625,[100,0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨627,[28,100,0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨628,[0,28,100,0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨629,[asset,0,28,100,0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  exact .refl _

theorem otherSeed (i : Input) (sender pool dx : Nat) :
    EVM.Path code i ⟨347,[],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩ 36
      ⟨370,[40,0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩ := by
  refine .first (g := 3) (b := ⟨352,[0x23b872dd],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (push4 rfl (by decide +kernel)) (by simp) ?_
  refine .first (g := 2) (b := ⟨353,[0,0x23b872dd],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨354,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (store (n := 128) rfl (by simp) (by decide)
      (replaceWord [] (write 32 sender ++ write 32 pool ++ write 32 dx) 1 (by simp)
        (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine .first (g := 3) (b := ⟨356,[36],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨357,[(EVM.read 32 (i.data.drop 36))],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨359,[96,(EVM.read 32 (i.data.drop 36))],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨360,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    (store (n := 128) rfl (by simp) (by decide)
      (replaceWord (write 32 0x23b872dd ++ write 32 sender ++ write 32 pool) [] dx (by simp)
        (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine .first (g := 3) (b := ⟨362,[32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨363,[0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨365,[100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨367,[28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨368,[0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨370,[40,0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    rfl (by simp) ?_
  exact .refl _

theorem otherTrade (i : Input) (sender pool dx dy x y asset mode : Nat) :
    EVM.Path code i ⟨646,[dx,dy,x,y,asset,mode],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩ 39
      ⟨669,[(54 ^^^ asset),0,28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩ := by
  refine .first (g := 3) (b := ⟨651,[0xa9059cbb,dx,dy,x,y,asset,mode],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (push4 rfl (by decide +kernel)) (by simp) ?_
  refine .first (g := 2) (b := ⟨652,[0,0xa9059cbb,dx,dy,x,y,asset,mode],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨653,[dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (store (n := 128) rfl (by simp) (by decide)
      (replaceWord [] (write 32 sender ++ write 32 pool ++ write 32 dx) 1 (by simp)
        (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine .first (g := 3) (b := ⟨654,[dy,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨656,[64,dy,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨657,[dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    (store (n := 128) rfl (by simp) (by decide)
      (replaceWord (write 32 0xa9059cbb ++ write 32 sender) (write 32 dx) pool (by simp)
        (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine .first (g := 3) (b := ⟨659,[32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨660,[0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨662,[68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨664,[28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨665,[0,28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨666,[asset,0,28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨668,[54,asset,0,28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨669,[(54 ^^^ asset),0,28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    rfl (by simp) ?_
  exact .refl _

end FormalEVM.V1.Prepare
