import Transport
import FormalEVM.Proof.Binary

namespace FormalEVM.Bridge.Pure
open FormalEVM.EVM

variable {c : DSL.Contract} {name : String} {sig cost yes no : Nat}
    {init rt : Bytes} {m : DSL.Method}

/-- One certificate with identical DSL contract, boot image and runtime on both sides. -/
structure Single (_ : Proof.Binary c name sig init rt cost yes no m) : Prop where
  cert : Proof.Binary c name sig init rt cost yes no m
  deploy : Implements init (Proof.boot rt cost)
  call : Implements rt (Proof.quote sig m yes no)

theorem single (cert : Proof.Binary c name sig init rt cost yes no m)
    (deploy : Equivalent init) (call : Equivalent rt) : Single cert :=
  ⟨cert, deploy.certifies cert.deploy, call.certifies cert.call⟩

end FormalEVM.Bridge.Pure
