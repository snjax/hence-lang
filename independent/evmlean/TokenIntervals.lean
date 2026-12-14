import TokenPrepare

namespace FormalEVM.Bridge.ERC20.Pool
open FormalEVM.EVM
open FormalEVM.V1.Prepare (replaceWord)
open Pure.Client (Span)
set_option maxRecDepth 15000
set_option maxHeartbeats 1400000

theorem otherSeed (i : Input) (sender pool dx : Nat) :
    Span V1.code i ⟨349,[],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩ 36
      ⟨372,[40,0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩ := by
  refine Span.first (fee := 3) (b := ⟨354,[0x23b872dd],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (push4 rfl (by decide +kernel) (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 2) (b := ⟨355,[0,0x23b872dd],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (Pure.simple .push0 rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨356,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (putWord rfl (by simp) (by simp) (by decide) (by simp [expand]; decide)
      (replaceWord [] (write 32 sender ++ write 32 pool ++ write 32 dx) 1 (by simp)
        (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine Span.first (fee := 3) (b := ⟨358,[36],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨359,[(EVM.read 32 (i.data.drop 36))],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (Pure.context .load rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨361,[96,(EVM.read 32 (i.data.drop 36))],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨362,[],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    (putWord rfl (by simp) (by simp) (by decide) (by simp [expand])
      (replaceWord (write 32 0x23b872dd ++ write 32 sender ++ write 32 pool) [] dx (by simp)
        (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine Span.first (fee := 3) (b := ⟨364,[32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 2) (b := ⟨365,[0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    (Pure.simple .push0 rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨367,[100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨369,[28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 2) (b := ⟨370,[0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    (Pure.simple .push0 rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨372,[40,0,28,100,0,32],write 32 0x23b872dd ++ write 32 sender ++ write 32 pool ++ write 32 (EVM.read 32 (i.data.drop 36))⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  exact .refl _

theorem otherTrade (i : Input) (sender pool dx dy x y asset mode : Nat) :
    Span V1.code i ⟨648,[dx,dy,x,y,asset,mode],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩ 39
      ⟨671,[(54 ^^^ asset),0,28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩ := by
  refine Span.first (fee := 3) (b := ⟨653,[0xa9059cbb,dx,dy,x,y,asset,mode],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (push4 rfl (by decide +kernel) (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 2) (b := ⟨654,[0,0xa9059cbb,dx,dy,x,y,asset,mode],write 32 1 ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (Pure.simple .push0 rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨655,[dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (putWord rfl (by simp) (by simp) (by decide) (by simp [expand]; decide)
      (replaceWord [] (write 32 sender ++ write 32 pool ++ write 32 dx) 1 (by simp)
        (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine Span.first (fee := 3) (b := ⟨656,[dy,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (Pure.simple .dup2 rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨658,[64,dy,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 pool ++ write 32 dx⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨659,[dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    (putWord rfl (by simp) (by simp) (by decide) (by simp [expand]; decide)
      (replaceWord (write 32 0xa9059cbb ++ write 32 sender) (write 32 dx) pool (by simp)
        (by simp [List.append_assoc]) (by simp [List.append_assoc]))) (by simp) ?_
  refine Span.first (fee := 3) (b := ⟨661,[32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 2) (b := ⟨662,[0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    (Pure.simple .push0 rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨664,[68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨666,[28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 2) (b := ⟨667,[0,28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    (Pure.simple .push0 rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨668,[asset,0,28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    (Pure.simple .dup10 rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨670,[54,asset,0,28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee := 3) (b := ⟨671,[(54 ^^^ asset),0,28,68,0,32,dx,dy,x,y,asset,mode],write 32 0xa9059cbb ++ write 32 sender ++ write 32 dy ++ write 32 dx⟩)
    (Pure.simple .bxor rfl (by simp) rfl (by simp)) (by decide) ?_
  exact .refl _

end FormalEVM.Bridge.ERC20.Pool
