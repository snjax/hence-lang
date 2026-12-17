import FormalEVM.IR.Auto.Remote.Sequence.Core
import FormalEVM.Proof.MemOps
import FormalEVM.EVM.Keccak

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 600000

theorem errorSelector : EVM.methodID "Error(string)" = 0x08c379a0 := by decide +kernel

theorem revertStep {j : State} {f : World.Frame} {p : Process}
    {pc off len : Nat} {xs ws : List Nat} {t : Storage.State} {raw : EVM.Bytes}
    (h : Point j f true pc (off::len::xs) ws t p)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 0xfd)
    (fits : off + len ≤ 32*ws.length)
    (data : EVM.slice (payload ws) off len = raw) :
    EVM.step (image p) (Pure.input p.env) p.cpu = .halt 0 true raw := by
  have price : EVM.expand (payload ws) off len = 0 := EVM.paidMemory (by simpa only [payload_size] using fits)
  rw [h.code,h.cpu]
  simp only [EVM.step,op,price,data]

theorem explainStep {j : State} {f : World.Frame} {p : Process}
    {pc off len : Nat} {xs ws : List Nat} {t : Storage.State} {msg : Reason}
    (h : Point j f true pc (off::len::xs) ws t p)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 0xfd)
    (fits : off + len ≤ 32*ws.length)
    (data : EVM.slice (payload ws) off len = reasonData msg) :
    EVM.step (image p) (Pure.input p.env) p.cpu = .halt 0 true (reasonData msg) :=
  revertStep h op fits data

/-- An ABI reason can start inside a word. Only the exact returned slice matters.
    Memory has already been paid for by the writes and external call sites. -/
theorem explain {σ : Type} {init j : State} {f : World.Frame} {Q : Postcondition σ}
    {pc off len : Nat} {xs ws : List Nat} {t : Storage.State} {msg : Reason}
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 0xfd)
    (fits : off + len ≤ 32*ws.length)
    (data : EVM.slice (payload ws) off len = reasonData msg) :
    At init j f Q pc (off::len::xs) ws t (.reason msg) := by
  intro p h _
  change Handles init f Q j p.observations (.reason msg) (eval init p)
  rw [halt (halt_pure (explainStep h op fits data) (Nat.zero_le _))]
  exact .explained

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
