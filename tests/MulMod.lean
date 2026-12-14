import FormalEVM.EVM.Machine
namespace FormalEVM.EVM.Tests

/-- The intermediate product is exactly 2^256. Truncating it would return zero. -/
example : step [0x09] ⟨[],0⟩ ⟨0,[2^255,2,3,42],[]⟩ =
    .next 8 ⟨1,[1,42],[]⟩ := rfl
example : step [0x09] ⟨[],0⟩ ⟨0,[11,12,0],[]⟩ =
    .next 8 ⟨1,[0],[]⟩ := rfl
example : step [0x09] ⟨[],0⟩ ⟨0,[11,12],[]⟩ = .exception := rfl
example : drive [0x09] ⟨[],0⟩ 2 7 ⟨0,[3,5,7],[]⟩ = .exception := rfl
example : drive [0x09] ⟨[],0⟩ 2 8 ⟨0,[3,5,7],[]⟩ = .done false [] 0 := rfl

end FormalEVM.EVM.Tests
