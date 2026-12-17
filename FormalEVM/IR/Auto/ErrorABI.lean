import FormalEVM.DSL.Fixed.Protocol
import FormalEVM.EVM.Keccak

namespace FormalEVM.DSL.Fixed

def ErrorDecl.selector (e : ErrorDecl) := EVM.methodID e.canonical

/-- Require unambiguous decoding within the declared error ABI. Reserve
    Solidity's built-in and reserved error selectors, even for zero arguments. -/
def ErrorDecl.catalogValid (errors : List ErrorDecl) : Bool :=
  let tags := errors.map ErrorDecl.selector
  errors.all ErrorDecl.valid &&
    tags.all (fun tag => ![0,0xffffffff,0x08c379a0,0x4e487b71].contains tag) &&
    tags.eraseDups.length == tags.length

def Reason.declared (errors : List ErrorDecl) : Reason → Bool
  | .text _ => true
  | .custom decl _ _ => errors.contains decl

/-- Error(string) uses its UTF-8 byte length and minimal right padding.
    A custom error contains a selector followed by its checked static words.
    Neither form accepts externally supplied selectors or pre-encoded bytes. -/
def Reason.encode : Reason → EVM.Bytes
  | .text message =>
    let text := message.toUTF8.toList
    EVM.write 4 0x08c379a0 ++ EVM.write 32 32 ++ EVM.write 32 text.length ++
      text ++ List.replicate ((32 - text.length % 32) % 32) 0
  | .custom decl values _ =>
    EVM.write 4 decl.selector ++ values.flatMap (EVM.write 32)

end FormalEVM.DSL.Fixed
