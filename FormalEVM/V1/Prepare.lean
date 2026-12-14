import FormalEVM.V1.Memory
import FormalEVM.Proof.Segments

namespace FormalEVM.V1.Prepare
open EVM
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem initSeed (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e ⟨301,[],[]⟩ s 22
      ⟨312,[],write 32 0x23b872dd ++ write 32 e.caller⟩ s := by
  refine Storage.first (g := 3) (b := ⟨306,[0x23b872dd],[]⟩) (t := s)
    (Storage.step_next (push4 rfl (by decide +kernel))) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨307,[0,0x23b872dd],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨308,[],write 32 0x23b872dd⟩) (t := s)
    (Storage.step_next (store (n := 0) rfl rfl (by decide) (by simpa only [List.nil_append] using appendWord (m := []) (offset := 0) (v := 0x23b872dd) rfl))) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨309,[e.caller],write 32 0x23b872dd⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨311,[32,e.caller],write 32 0x23b872dd⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨312,[],write 32 0x23b872dd ++ write 32 e.caller⟩) (t := s)
    (Storage.step_next (store (n := 32) rfl (by simp) (by decide) (appendWord (by simp)))) (by simp) ?_
  exact .refl _ _

theorem initTrade (i : Input) (e : Storage.Env) (s : Storage.State) (dx dy x y asset mode : Nat) :
    Storage.Plain code i e ⟨603,[dx,dy,x,y,asset,mode],[]⟩ s 22
      ⟨614,[dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 e.caller⟩ s := by
  refine Storage.first (g := 3) (b := ⟨608,[0x23b872dd,dx,dy,x,y,asset,mode],[]⟩) (t := s)
    (Storage.step_next (push4 rfl (by decide +kernel))) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨609,[0,0x23b872dd,dx,dy,x,y,asset,mode],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨610,[dx,dy,x,y,asset,mode],write 32 0x23b872dd⟩) (t := s)
    (Storage.step_next (store (n := 0) rfl rfl (by decide) (by simpa only [List.nil_append] using appendWord (m := []) (offset := 0) (v := 0x23b872dd) rfl))) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨611,[e.caller,dx,dy,x,y,asset,mode],write 32 0x23b872dd⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨613,[32,e.caller,dx,dy,x,y,asset,mode],write 32 0x23b872dd⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨614,[dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 e.caller⟩) (t := s)
    (Storage.step_next (store (n := 32) rfl (by simp) (by decide) (appendWord (by simp)))) (by simp) ?_
  exact .refl _ _

theorem bodySeed (i : Input) (sender pool : Nat) :
    EVM.Path code i ⟨313,[pool],write 32 0x23b872dd ++ write 32 sender⟩ 40
      ⟨332,[30,0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩ := by
  refine .first (g := 3) (b := ⟨315,[64,pool],write 32 0x23b872dd ++ write 32 sender⟩)
    rfl (by simp) ?_
  refine .first (g := 6) (b := ⟨316,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    (store (n := 64) rfl (by simp) (by decide) (appendWord (by simp))) (by simp) ?_
  refine .first (g := 3) (b := ⟨318,[4],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨319,[(EVM.read 32 (i.data.drop 4))],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨321,[96,(EVM.read 32 (i.data.drop 4))],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    rfl (by simp) ?_
  refine .first (g := 6) (b := ⟨322,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    (store (n := 96) rfl (by simp) (by decide) (appendWord (by simp))) (by simp) ?_
  refine .first (g := 3) (b := ⟨324,[32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨325,[0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨327,[100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨329,[28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨330,[0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨332,[30,0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    rfl (by simp) ?_
  exact .refl _

theorem bodyTrade (i : Input) (sender pool dx dy x y asset mode : Nat) :
    EVM.Path code i ⟨615,[pool,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender⟩ 37
      ⟨631,[asset,0,28,100,0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩ := by
  refine .first (g := 3) (b := ⟨617,[64,pool,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender⟩)
    rfl (by simp) ?_
  refine .first (g := 6) (b := ⟨618,[dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    (store (n := 64) rfl (by simp) (by decide) (appendWord (by simp))) (by simp) ?_
  refine .first (g := 3) (b := ⟨619,[dx,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨621,[96,dx,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    rfl (by simp) ?_
  refine .first (g := 6) (b := ⟨622,[dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (store (n := 96) rfl (by simp) (by decide) (appendWord (by simp))) (by simp) ?_
  refine .first (g := 3) (b := ⟨624,[32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨625,[0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨627,[100,0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨629,[28,100,0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨630,[0,28,100,0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨631,[asset,0,28,100,0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  exact .refl _

theorem otherSeed (i : Input) (sender pool dx : Nat) :
    EVM.Path code i ⟨349,[],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩ 36
      ⟨372,[40,0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩ := by
  refine .first (g := 3) (b := ⟨354,[0x23b872dd],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (push4 rfl (by decide +kernel)) (by simp) ?_
  refine .first (g := 2) (b := ⟨355,[0,0x23b872dd],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨356,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (store (n := 128) rfl (by simp) (by decide)
      (replaceWord [] (write 32 sender ++ write 32 pool ++ write 32 dx) 1 (by simp)
        (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine .first (g := 3) (b := ⟨358,[36],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨359,[(EVM.read 32 (i.data.drop 36))],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨361,[96,(EVM.read 32 (i.data.drop 36))],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨362,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    (store (n := 128) rfl (by simp) (by decide)
      (replaceWord (write 32 0x23b872dd ++ write 32 sender ++ write 32 pool) [] dx (by simp)
        (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine .first (g := 3) (b := ⟨364,[32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨365,[0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨367,[100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨369,[28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨370,[0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨372,[40,0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    rfl (by simp) ?_
  exact .refl _

theorem otherTrade (i : Input) (sender pool dx dy x y asset mode : Nat) :
    EVM.Path code i ⟨648,[dx,dy,x,y,asset,mode],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩ 39
      ⟨671,[(54 ^^^ asset),0,28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩ := by
  refine .first (g := 3) (b := ⟨653,[0xa9059cbb,dx,dy,x,y,asset,mode],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (push4 rfl (by decide +kernel)) (by simp) ?_
  refine .first (g := 2) (b := ⟨654,[0,0xa9059cbb,dx,dy,x,y,asset,mode],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨655,[dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (store (n := 128) rfl (by simp) (by decide)
      (replaceWord [] (write 32 sender ++ write 32 pool ++ write 32 dx) 1 (by simp)
        (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine .first (g := 3) (b := ⟨656,[dy,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨658,[64,dy,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨659,[dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    (store (n := 128) rfl (by simp) (by decide)
      (replaceWord (write 32 0xa9059cbb ++ write 32 sender) (write 32 dx) pool (by simp)
        (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine .first (g := 3) (b := ⟨661,[32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨662,[0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨664,[68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨666,[28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 2) (b := ⟨667,[0,28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨668,[asset,0,28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨670,[54,asset,0,28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨671,[(54 ^^^ asset),0,28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    rfl (by simp) ?_
  exact .refl _

end FormalEVM.V1.Prepare
