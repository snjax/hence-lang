import ClientSpan

namespace FormalEVM.Bridge.Pure.Client
open Ethereum (State UInt256)
open FormalEVM.EVM FormalEVM.Proof LibraryClient
open FormalEVM.World (Address)
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

variable {sig : Nat} {a : Address} {i : Input} {pc x : Nat} {m : Bytes} {st : List Nat}

theorem length : (runtime sig a).length = 67 := rfl

theorem imm (hit : (runtime sig a)[pc]? = some 96)
    (arg : read 1 ((runtime sig a).drop (pc+1)) = x) (fit : pc+2 ≤ 67)
    (height : (x::st).length ≤ 1024) :
    Transition (runtime sig a) i ⟨pc,st,m⟩ 3 ⟨pc+2,x::st,m⟩ := by
  subst x
  exact push 96 .PUSH1 1 hit rfl rfl (by decide) (by decide) (by rw [length]; exact fit)
    (by unfold EVM.step; rw [hit]; rfl) height

theorem imm4 (hit : (runtime sig a)[pc]? = some 99)
    (arg : read 4 ((runtime sig a).drop (pc+1)) = x) (fit : pc+5 ≤ 67)
    (height : (x::st).length ≤ 1024) :
    Transition (runtime sig a) i ⟨pc,st,m⟩ 3 ⟨pc+5,x::st,m⟩ := by
  subst x
  exact push 99 .PUSH4 4 hit rfl rfl (by decide) (by decide) (by rw [length]; exact fit)
    (by unfold EVM.step; rw [hit]; rfl) height

theorem imm20 (hit : (runtime sig a)[pc]? = some 115)
    (arg : read 20 ((runtime sig a).drop (pc+1)) = x) (fit : pc+21 ≤ 67)
    (height : (x::st).length ≤ 1024) :
    Transition (runtime sig a) i ⟨pc,st,m⟩ 3 ⟨pc+21,x::st,m⟩ := by
  subst x
  exact push 115 .PUSH20 20 hit rfl rfl (by decide) (by decide) (by rw [length]; exact fit)
    (by unfold EVM.step; rw [hit]; rfl) height

private theorem readID (bound : sig < 2^32) : read 4 ((runtime sig a).drop 12) = sig := by
  have split : (runtime sig a).drop 12 = write 4 sig ++ (runtime sig a).drop 16 := rfl
  rw [split,Inline.read_prefix,read_write]
  exact Nat.mod_eq_of_lt bound

private theorem readLink : read 20 ((runtime sig a).drop 33) = a.val := by
  have split : (runtime sig a).drop 33 = write 20 a.val ++ (runtime sig a).drop 53 := rfl
  rw [split,Inline.read_prefix,read_write,Nat.mod_eq_of_lt a.isLt]

theorem gate (i : Input) (bound : sig < 2^32) :
    Span (runtime sig a) i {} 46 ⟨if accepts sig i then 21 else 58,[],[]⟩ := by
  let short := flag (i.data.length < 68)
  let bad := i.value ||| short
  let mismatch := sig ^^^ read 4 i.data
  have eq : mismatch ||| bad = 0 ↔ accepts sig i := by
    rw [Nat.or_eq_zero_iff]
    have q : bad = 0 ↔ LibraryABI.allowed i := LibraryABI.test i
    unfold mismatch
    rw [q,xor_zero]
    exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩
  refine Span.first (fee:=3) (b:=⟨2,[68],[]⟩) (imm rfl rfl (by simp) (by simp)) (by simp) ?_
  refine Span.first (fee:=2) (b:=⟨3,[i.data.length,68],[]⟩) (context .size rfl (by simp) rfl (by simp)) (by simp) ?_
  refine Span.first (fee:=3) (b:=⟨4,[short],[]⟩) (simple .lt rfl (by simp) rfl (by simp)) (by simp) ?_
  refine Span.first (fee:=2) (b:=⟨5,[i.value,short],[]⟩) (context .value rfl (by simp) rfl (by simp)) (by simp) ?_
  refine Span.first (fee:=3) (b:=⟨6,[bad],[]⟩) (simple .bor rfl (by simp) rfl (by simp)) (by simp) ?_
  refine Span.first (fee:=2) (b:=⟨7,[0,bad],[]⟩) (simple .push0 rfl (by simp) rfl (by simp)) (by simp) ?_
  refine Span.first (fee:=3) (b:=⟨8,[read 32 i.data,bad],[]⟩) (context .load rfl (by simp) rfl (by simp)) (by simp) ?_
  refine Span.first (fee:=3) (b:=⟨10,[224,read 32 i.data,bad],[]⟩) (imm rfl rfl (by simp) (by simp)) (by simp) ?_
  refine Span.first (fee:=3) (b:=⟨11,[read 4 i.data,bad],[]⟩) (simple .right rfl (by simp) (by rw [← EVM.selector]; rfl) (by simp)) (by simp) ?_
  refine Span.first (fee:=3) (b:=⟨16,[sig,read 4 i.data,bad],[]⟩) (imm4 rfl (readID bound) (by simp) (by simp)) (by simp) ?_
  refine Span.first (fee:=3) (b:=⟨17,[mismatch,bad],[]⟩) (simple .bxor rfl (by simp) rfl (by simp)) (by simp) ?_
  refine Span.first (fee:=3) (b:=⟨18,[mismatch ||| bad],[]⟩) (simple .bor rfl (by simp) rfl (by simp)) (by simp) ?_
  refine Span.first (fee:=3) (b:=⟨20,[58,mismatch ||| bad],[]⟩) (imm rfl rfl (by simp) (by simp)) (by simp) ?_
  simp only [← eq]
  exact .first (fee:=10) (branchTransition rfl shortDest (by simp)) (by simp) (.refl _)

theorem copier : Span (runtime sig a) i ⟨21,[],[]⟩ 7 ⟨25,[0,0,68],[]⟩ := by
  refine Span.first (fee:=3) (b:=⟨23,[68],[]⟩) (imm rfl rfl (by simp) (by simp)) (by simp) ?_
  refine Span.first (fee:=2) (b:=⟨24,[0,68],[]⟩) (simple .push0 rfl (by simp) rfl (by simp)) (by simp) ?_
  refine Span.first (fee:=2) (b:=⟨25,[0,0,68],[]⟩) (simple .push0 rfl (by simp) rfl (by simp)) (by simp) ?_
  exact .refl _

theorem setup : Span (runtime sig a) i ⟨26,[],m⟩ 13 ⟨53,[a.val,0,68,0,32],m⟩ := by
  refine Span.first (fee:=3) (b:=⟨28,[32],m⟩) (imm rfl rfl (by simp) (by simp)) (by simp) ?_
  refine Span.first (fee:=2) (b:=⟨29,[0,32],m⟩) (simple .push0 rfl (by simp) rfl (by simp)) (by simp) ?_
  refine Span.first (fee:=3) (b:=⟨31,[68,0,32],m⟩) (imm rfl rfl (by simp) (by simp)) (by simp) ?_
  refine Span.first (fee:=2) (b:=⟨32,[0,68,0,32],m⟩) (simple .push0 rfl (by simp) rfl (by simp)) (by simp) ?_
  refine Span.first (fee:=3) (b:=⟨53,[a.val,0,68,0,32],m⟩) (imm20 rfl readLink (by simp) (by simp)) (by simp) ?_
  exact .refl _

end FormalEVM.Bridge.Pure.Client
