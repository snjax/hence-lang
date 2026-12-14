import FormalEVM.EVM.Storage

namespace FormalEVM.V1
open EVM

def seedTopic : Nat := keccak "Seed(address,uint256,uint256)".toUTF8.toList
def swapTopic : Nat := keccak "Swap(address,address,uint256,uint256)".toUTF8.toList

def seedLog (self caller a b : Nat) : Storage.Log :=
  ⟨self,[seedTopic,caller],write 32 a ++ write 32 b⟩

def swapLog (self caller asset dx dy : Nat) : Storage.Log :=
  ⟨self,[swapTopic,caller,asset],write 32 dx ++ write 32 dy⟩

end FormalEVM.V1
