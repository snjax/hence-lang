import TokenPrepare

namespace FormalEVM.Bridge.ERC20.Pool
open FormalEVM.EVM
open FormalEVM.V1.Prepare (appendWord)
open Pure.Client (Span)
set_option maxRecDepth 15000
set_option maxHeartbeats 1400000

theorem bodySeed (i : Input) (sender pool : Nat) :
    Span V1.code i ⟨313,[pool],write 32 0x23b872dd ++ write 32 sender⟩ 40
      ⟨332,[30,0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩ := by
  refine Span.first (fee := 3) (b := ⟨315,[64,pool],write 32 0x23b872dd ++ write 32 sender⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 6) (b := ⟨316,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    (putWord rfl (by simp) (by simp) (by decide) (by simp [expand]; decide) (appendWord (by simp))) (by simp) ?_
  refine Span.first (fee := 3) (b := ⟨318,[4],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨319,[(EVM.read 32 (i.data.drop 4))],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    (Pure.context .load rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨321,[96,(EVM.read 32 (i.data.drop 4))],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 6) (b := ⟨322,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    (putWord rfl (by simp) (by simp) (by decide) (by simp [expand]; decide) (appendWord (by simp [List.append_assoc]))) (by simp) ?_
  refine Span.first (fee := 3) (b := ⟨324,[32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 2) (b := ⟨325,[0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    (Pure.simple .push0 rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨327,[100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨329,[28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 2) (b := ⟨330,[0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    (Pure.simple .push0 rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨332,[30,0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 4))⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  exact .refl _

theorem bodyTrade (i : Input) (sender pool dx dy x y asset mode : Nat) :
    Span V1.code i ⟨615,[pool,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender⟩ 37
      ⟨631,[asset,0,28,100,0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩ := by
  refine Span.first (fee := 3) (b := ⟨617,[64,pool,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 6) (b := ⟨618,[dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    (putWord rfl (by simp) (by simp) (by decide) (by simp [expand]; decide) (appendWord (by simp))) (by simp) ?_
  refine Span.first (fee := 3) (b := ⟨619,[dx,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    (Pure.simple .dup1 rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨621,[96,dx,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 6) (b := ⟨622,[dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (putWord rfl (by simp) (by simp) (by decide) (by simp [expand]; decide) (appendWord (by simp [List.append_assoc]))) (by simp) ?_
  refine Span.first (fee := 3) (b := ⟨624,[32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 2) (b := ⟨625,[0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (Pure.simple .push0 rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨627,[100,0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨629,[28,100,0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 2) (b := ⟨630,[0,28,100,0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (Pure.simple .push0 rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨631,[asset,0,28,100,0,32,dx,dy,x,y,asset,mode],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (Pure.simple .dup10 rfl (by simp) rfl (by simp)) (by decide) ?_
  exact .refl _

end FormalEVM.Bridge.ERC20.Pool
