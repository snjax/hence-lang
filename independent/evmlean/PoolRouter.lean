import PoolEntry
import FormalEVM.V1.Dispatch

namespace FormalEVM.Bridge.ERC20.Pool.Router
open FormalEVM.EVM
open FormalEVM.V1 (router Method sig table entry slot header failed)
open Pure.Client (Span)
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000

private theorem selectorPath (i : Input) :
    Span V1.code i ⟨7,[],[]⟩ 11 ⟨12,[sig i],[]⟩ := by
  refine Span.first (fee:=2) (b:=⟨8,[0],[]⟩)
    (Pure.simple .push0 rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨9,[read 32 (i.data.drop 0)],[]⟩)
    (Pure.context .load rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨11,[224,read 32 (i.data.drop 0)],[]⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨12,[read 32 (i.data.drop 0) >>> 224],[]⟩)
    (Pure.simple .right rfl (by simp) rfl (by simp)) (by decide) ?_
  rw [List.drop_zero,selector]
  exact .refl _

private theorem hashPath (i : Input) :
    Span V1.code i ⟨12,[sig i],[]⟩ 18 ⟨52,[slot (sig i),table,sig i],[]⟩ := by
  refine Span.first (fee:=3) (b:=⟨45,[table,sig i],[]⟩)
    (Pure.push 127 .PUSH32 32 rfl rfl rfl (by decide) (by decide) (by decide +kernel)
      rfl (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨46,[sig i,table,sig i],[]⟩)
    (Pure.simple .dup2 rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨48,[25,sig i,table,sig i],[]⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨49,[sig i >>> 25,table,sig i],[]⟩)
    (Pure.simple .right rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨51,[31,sig i >>> 25,table,sig i],[]⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨52,[slot (sig i),table,sig i],[]⟩)
    (Pure.simple .band rfl (by simp) rfl (by simp)) (by decide) ?_
  exact .refl _

private theorem reach (i : Input) (idx t s : Nat)
    (ok : (byteAt idx t <<< 1) % modulus ∈ jumpdests V1.code) :
    Span V1.code i ⟨52,[idx,t,s],[]⟩ 17 ⟨(byteAt idx t <<< 1)%modulus,[s],[]⟩ := by
  refine Span.first (fee:=3) (b:=⟨53,[byteAt idx t,s],[]⟩)
    (Pure.simple .byte rfl (by simp) rfl (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨55,[1,byteAt idx t,s],[]⟩)
    (push1 rfl rfl (by decide +kernel) (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨56,[(byteAt idx t <<< 1)%modulus,s],[]⟩)
    (Pure.simple .left rfl (by simp) rfl (by simp)) (by decide) ?_
  exact .first (Pure.jumpTransition rfl (destination ok) (by simp))
    (by decide) (.refl _)

theorem jumpTable (i : Input) :
    Span V1.code i router.start router.cost ⟨router.target (read 4 i.data),[sig i],[]⟩ := by
  have eq : entry (slot (sig i)) = router.target (read 4 i.data) := V1.locations ⟨_,V1.index _⟩
  rw [←eq]
  exact ((selectorPath i).trans (hashPath i)).trans
    (reach i (slot (sig i)) table (sig i) (V1.safe ⟨_,V1.index _⟩))

private def Guard (i : Input) (pc sel len : Nat) :=
  Span V1.code i ⟨pc,[sig i],[]⟩ (if len = 4 then 20 else 31)
    ⟨if Proof.Router.failure sel len i = 0 then (if len = 4 then pc+10 else pc+15)
      else 58,[],[]⟩

private theorem compare (i : Input) (pc sel : Nat) (h0 : V1.code[pc]? = some 0x5b)
    (h1 : V1.code[pc+1]? = some 0x63) (key : read 4 (V1.code.drop (pc+2)) = sel)
    (h6 : V1.code[pc+6]? = some 0x18) :
    Span V1.code i ⟨pc,[sig i],[]⟩ 7 ⟨pc+7,[sel ^^^ sig i],[]⟩ := by
  refine Span.first (fee:=1) (b:=⟨pc+1,[sig i],[]⟩)
    (Pure.simple .jumpdest h0 (by simp) (by unfold step; rw [h0]; rfl) (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨pc+6,[sel,sig i],[]⟩)
    (push4 h1 key (Nat.le_of_lt (List.getElem?_eq_some_iff.mp h6).choose)
      (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨pc+7,[sel ^^^ sig i],[]⟩) (Pure.simple .bxor h6 (by simp)
    (by unfold step; rw [h6]; rfl) (by simp)) (by decide) ?_
  exact .refl _

private theorem skip (i : Input) (pc bad : Nat)
    (h : V1.code[pc]? = some 0x60) (addr : read 1 (V1.code.drop (pc+1)) = 58)
    (jump : V1.code[pc+2]? = some 0x57) :
    Span V1.code i ⟨pc,[bad],[]⟩ 13 ⟨if bad = 0 then pc+3 else 58,[],[]⟩ := by
  refine Span.first (fee:=3) (b:=⟨pc+2,[58,bad],[]⟩)
    (push1 h addr (Nat.le_of_lt (List.getElem?_eq_some_iff.mp jump).choose)
      (by simp)) (by decide) ?_
  exact .first (Pure.branchTransition jump denyDest (by decide)) (by decide) (.refl _)

private theorem short (i : Input) (pc sel : Nat)
    (h0 : V1.code[pc]? = some 0x5b) (h1 : V1.code[pc+1]? = some 0x63)
    (key : read 4 (V1.code.drop (pc+2)) = sel) (h6 : V1.code[pc+6]? = some 0x18)
    (h7 : V1.code[pc+7]? = some 0x60) (addr : read 1 (V1.code.drop (pc+8)) = 58)
    (jump : V1.code[pc+9]? = some 0x57) : Guard i pc sel 4 :=
  (compare i pc sel h0 h1 key h6).trans (skip i (pc+7) _ h7 addr jump)

private theorem long (i : Input) (pc sel len : Nat) (ne : len ≠ 4)
    (h0 : V1.code[pc]? = some 0x5b) (h1 : V1.code[pc+1]? = some 0x63)
    (key : read 4 (V1.code.drop (pc+2)) = sel) (h6 : V1.code[pc+6]? = some 0x18)
    (h7 : V1.code[pc+7]? = some 0x60) (arg : read 1 (V1.code.drop (pc+8)) = len)
    (h9 : V1.code[pc+9]? = some 0x36) (h10 : V1.code[pc+10]? = some 0x10)
    (h11 : V1.code[pc+11]? = some 0x17) (h12 : V1.code[pc+12]? = some 0x60)
    (addr : read 1 (V1.code.drop (pc+13)) = 58) (jump : V1.code[pc+14]? = some 0x57) :
    Guard i pc sel len := by
  simp only [Guard,Proof.Router.failure,ite_eq_right ne]
  refine (compare i pc sel h0 h1 key h6).trans (extra:=24) ?_
  refine Span.first (fee:=3) (b:=⟨pc+9,[len,sel ^^^ sig i],[]⟩)
    (push1 h7 arg (Nat.le_of_lt (List.getElem?_eq_some_iff.mp h9).choose)
      (by simp)) (by decide) ?_
  refine Span.first (fee:=2) (b:=⟨pc+10,[i.data.length,len,sel ^^^ sig i],[]⟩)
    (Pure.context .size h9 (by simp) (by unfold step; rw [h9]; rfl) (by simp)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨pc+11,[flag (i.data.length < len),sel ^^^ sig i],[]⟩)
    (Pure.simple .lt h10 (by simp) (by unfold step; rw [h10]; rfl) (by simp)) (by decide) ?_
  refine Span.first (fee:=3)
    (b:=⟨pc+12,[flag (i.data.length < len) ||| (sel ^^^ sig i)],[]⟩)
    (Pure.simple .bor h11 (by simp) (by unfold step; rw [h11]; rfl) (by simp)) (by decide) ?_
  exact skip i (pc+12) _ h12 addr jump

theorem checked (m : Method) (i : Input) :
    Span V1.code i ⟨router.startPC m,[read 4 i.data],[]⟩ (router.guardCost m)
      ⟨if router.Matches m i then router.bodyPC m else router.rejectPC,[],[]⟩ := by
  obtain ⟨id,size,last,_⟩ := V1.binding m
  have eq : Proof.Router.failure (header m).selector (header m).size i = 0 ↔ router.Matches m i :=
    Proof.Router.check id size last
  have g : Guard i (header m).start (header m).selector (header m).size := by
    cases m <;> first | apply short | apply long
    all_goals first | rfl | decide +kernel
  have next : (if (header m).size = 4 then (header m).start+10 else (header m).start+15) =
      router.bodyPC m := by cases m <;> rfl
  unfold Guard at g
  simp only [next,eq] at g
  exact g

end FormalEVM.Bridge.ERC20.Pool.Router
