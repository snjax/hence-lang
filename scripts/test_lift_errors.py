"""Check custom-error byte windows through the production lifter and Sequence replay."""

import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import lift, lift_remote


def lifted(name, code):
    trace = lift_remote.trace(code, 0, effects=True, mixed=True, arithmetic=True)
    return f"""
def {name} : Trace := {trace}
def {name}Code : Bytes := {list(code)}
example : {name}.check {name}Code (jumpdests {name}Code) {len(lift.ACQUIRE)} = true := by decide +kernel
"""


def controls():
    # Require n ≤ balance. The error words come from CALLER, SLOAD and CALLDATALOAD.
    guard = lift.ACQUIRE + bytes.fromhex("5f5460043511601157") + lift.RELEASE
    debit = guard + bytes.fromhex("5b63e450d38c5f52336020525f546040526004356060526064601cfd")
    # A zero-argument error with a leading zero byte in its four-byte selector.
    pause = guard + bytes.fromhex("5b62f6639e5f526004601cfd")
    # Empty REVERT for dirty addresses, custom REVERT for a wrong caller, LOG1 on success.
    permit = (lift.ACQUIRE + bytes.fromhex(
        "60043560a01c603d573360043518604157"
        "7f97088ec3606cfe8cc112180570d03fcde05f9b8e1bfef8e27784eaf5dd5691b65f5fa1")
        + lift.RELEASE + lift.REJECT
        + bytes.fromhex("5b6308cca56b5f52336020526004356040526044601cfd"))
    swapped = debit.replace(bytes.fromhex("5f54604052600435606052"), bytes.fromhex("6004356040525f54606052"))
    damaged = []
    for pos in (debit.index(bytes.fromhex("e450d38c")), -4, -2):
        bad = bytearray(debit)
        bad[pos] ^= 1
        damaged.append(f"""
example : debit.check {list(bad)} (jumpdests debitCode) 4 = false := by decide +kernel""")

    hints = (lifted("debit", debit) + lifted("swapped", swapped)
             + lifted("pause", pause) + lifted("permit", permit))
    return """import FormalEVM.IR.Auto.Remote.Sequence.ErrorReplay

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
""" + hints + "".join(damaged) + """
def insufficient : ErrorDecl := ⟨"ERC20InsufficientBalance", [.scalar .address, .scalar .uint, .scalar .uint]⟩
def paused : ErrorDecl := ⟨"Paused316", []⟩
def denied : ErrorDecl := ⟨"WrongSender", [.scalar .address, .scalar .address]⟩
def settled : Event := ⟨"Settled", []⟩
def events := [settled]
def errors := [insufficient, paused]
def denials := [denied]
def layout (a : Nat) := [a]
abbrev matchesSpec := Semantics (Eventful.Ready (fun a => a < 2^256) layout) layout

def pay : Endpoint Nat := action "pay" [.scalar .uint] fun a e n =>
    show DSL.Fixed.Flow (Result Nat) from do
      requireOr (n ≤ a) insufficient [e.sender, a, n]
      return {state := a}
def stop : Endpoint Nat := action "stop" [.scalar .uint] fun a _ n =>
    show DSL.Fixed.Flow (Result Nat) from do
      requireOr (n ≤ a) paused []
      return {state := a}
def settle : Endpoint Nat := action "settle" [.scalar .address] fun a e y =>
    show DSL.Fixed.Flow (Result Nat) from do
      requireOr (y = e.sender) denied [e.sender, y]
      return {state := a, logs := [⟨settled, []⟩]}

example : matchesSpec pay debit := by
  unfold pay
  replay_sequence_errors errors [debit,layout]

-- The mutated bytes have their own matching trace. It must fail semantic replay.
example : True := by
  fail_if_success
    have _wrong : matchesSpec pay swapped := by
      unfold pay
      replay_sequence_errors errors [swapped,layout]
  trivial

example : matchesSpec stop pause := by
  unfold stop
  replay_sequence_errors errors [pause,layout]

attribute [local simp ↓] nextStep arithmeticAdd arithmeticSub in
example : matchesSpec settle permit := by
  unfold settle
  replay_sequence_errors denials withEvents events narrow [permit,layout,DSL.Checked.add,modulus]

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
"""


if __name__ == "__main__":
    subprocess.run(["lean", "--trust=0", "--stdin"], text=True, input=controls(), cwd=ROOT,
                   env=dict(os.environ, LEAN_PATH=str(ROOT / ".lake/build/lib/lean")), check=True)
    print("Checked typed errors, exact memory windows, narrow inputs and rejection of reordered arguments.")
