import Transport
import FormalEVM.Proof.LibraryABI

namespace FormalEVM.Bridge.Pure
open FormalEVM.EVM

variable {c : DSL.Contract} {init rt : Bytes} {base total cost : Nat}
    {invalid unknown : Input → Nat} {rs : List Proof.LibraryABI.Row}

/-- The invoice covers valid rows, bad lengths, value and unknown selectors. -/
structure Multiple (_ : Proof.LibraryABI.Certified c init rt base total invalid unknown rs)
    (cost : Nat) : Prop where
  cert : Proof.LibraryABI.Certified c init rt base total invalid unknown rs
  deploy : Implements init (Proof.boot rt cost)
  call : Implements rt (Proof.LibraryABI.invoice rs invalid unknown)

theorem multiple (cert : Proof.LibraryABI.Certified c init rt base total invalid unknown rs)
    (creation : ∀ i gas, run init i gas = (Proof.boot rt cost i).settle gas)
    (deploy : Equivalent init) (call : Equivalent rt) : Multiple cert cost :=
  ⟨cert, deploy.certifies creation, call.certifies cert.actual⟩

end FormalEVM.Bridge.Pure
