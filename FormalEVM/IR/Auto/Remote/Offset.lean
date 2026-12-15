import FormalEVM.IR.Auto.Remote.Token
import FormalEVM.IR.Auto.Offset

/-! Check the ABI continuation at the call site and any out-of-line return
    helpers using the same paged suffixes as the surrounding instructions.
    These equalities are independent of the image, branch targets and ABI. -/
namespace FormalEVM.IR.Auto.Offset
open EVM World.Execution World.Execution.AbiCall FrameProof.Remote

private def rejects (c : EVM.Bytes) (labels : List Nat) (d ret : Nat) :=
  decide (d ∈ labels) && decide (ret ∈ labels) &&
  test c d [.op 91,.op 95,.op 95,.op 253]

def readCall (c : EVM.Bytes) (labels : List Nat) (pc d ret : Nat) :=
  test c pc [.op 90,.op 250] &&
  test c (pc+2) [.op 21,.lit 1 d,.op 87] &&
  test c (pc+6) [.op 61,.lit 1 32,.op 24,.lit 1 d,.op 87] &&
  test c (pc+13) [.op 95,.op 81,.op 144,.op 86] &&
  rejects c labels d ret

theorem readCall_eq : readCheck = readCall := by
  funext c labels pc d ret
  simp only [readCheck, StaticRead.exactGuard, readCall, rejects, test_eq, Bool.and_assoc]

private def word (c : EVM.Bytes) (pc d : Nat) :=
  test c pc [.op 91] &&
  test c (pc+1) [.op 61,.lit 1 32,.op 24,.lit 1 d,.op 87] &&
  test c (pc+8) [.op 95,.op 81,.lit 1 1,.op 24,.lit 1 d,.op 87] &&
  test c (pc+16) [.op 91,.op 86]

private def coin (c : EVM.Bytes) (labels : List Nat) (pc d t : Nat) :=
  test c pc [.op 91] &&
  test c (pc+1) [.op 21,.lit 1 d,.op 87] &&
  test c (pc+5) [.op 80,.op 61,.op 21,.lit 2 (t+16),.op 87] &&
  test c (pc+12) [.lit 2 t,.op 86] &&
  decide (t ∈ labels) && decide (t+16 ∈ labels) && word c t d

private def ack (mode : Ack) (c : EVM.Bytes) (labels : List Nat) (pc d : Nat) :=
  match mode with
  | .direct =>
    test c pc [.op 95,.op 81,.lit 1 1,.op 20,.op 22] &&
    test c (pc+6) [.op 61] && test c (pc+7) [.lit 1 32] &&
    test c (pc+9) [.op 20,.op 22,.op 21,.lit 1 d,.op 87]
  | .strict => test c pc [.op 21,.lit 1 d,.op 87] && word c (pc+4) d
  | .optional t => coin c labels pc d t
  | .shared via t =>
    test c pc [.lit 2 via,.op 86] && decide (via ∈ labels) && coin c labels via d t

def tokenCall (mode : Ack) (c : EVM.Bytes) (labels : List Nat) (pc d ret : Nat) :=
  test c pc [.op 90,.op 241] && ack mode c labels (pc+2) d &&
  decide (d ∈ labels) && mode.resumeAt labels (pc+2) ret &&
  test c d [.op 91,.op 95,.op 95,.op 253]

theorem tokenCall_eq : Token.check = tokenCall := by
  funext mode c labels pc d ret
  cases mode <;>
    simp only [Token.check, Ack.check, Ack.layout, coinCheck, wordCheck, tokenCall, ack, coin,
      word, test_eq, Bool.and_assoc]

end FormalEVM.IR.Auto.Offset
