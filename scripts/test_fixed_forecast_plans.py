"""Exercise Forecast's executable token model without building a client package."""
import json
import subprocess

import fixed_prediction_inputs as inputs
import lake_build


MODULE = "FormalEVM.IR.Auto.Batch.ForecastBatch"

PROGRAM = """
namespace FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast.Tests
open DSL.Fixed

-- 300 is the client of token 200. It can spend its own 2 or pull from 400.
def seed (n : Nat) : TokenSeed.Seed :=
  { address := 200, creator := 100, transfers := [(400,10),(300,2)],
    approvals := [(400,300,n)] }

def request (m : Token.Method) (args : List Nat) (target : Nat := 200) : Request :=
  ⟨target, TokenPeer.interface m, args⟩

def balance (who : Nat) := request .balanceOf [who]
def quota := request .allowance [400,300]
def pull (n : Nat) := request .transferFrom [400,300,n]
def send (n : Nat) := request .transfer [400,n]

-- Preserve every response so a stale intermediate book is observable.
def program : List Request → List Nat → DSL.Fixed.Flow (DSL.Fixed.Result Unit)
  | [], vs => .done {state := (), values := vs}
  | r::rs, vs => .call r fun
    | .returned [v] => program rs (vs ++ [v])
    | _ => .fail

def trial (limit : Nat) (rs : List Request) (reads := false)
    (schedule : List Header := rs.map (·.method)) : Option (List Nat) := do
  let l ← prepare 300 [seed limit]
  let p ← predict [200] 300 reads l schedule (program rs [])
  return p.result.values

#guard (prepare 300 [seed 1, {seed 2 with address := 201}]).isSome
#guard (prepare 300 []).isNone
#guard (prepare 300 [seed 1, seed 2]).isNone
#guard (prepare 300 [{seed 1 with address := 300}]).isNone
#guard (prepare 300 [{seed 1 with creator := 0}]).isNone
#guard (prepare 300 [{seed 1 with transfers := [(0,1)]}]).isNone
#guard (prepare 300 [{seed 1 with transfers := [(400,10^24),(300,1)]}]).isNone
#guard (prepare 300 [seed (2^256)]).isNone

#guard trial 9 [request .totalSupply [],balance 100,balance 400,balance 300,quota] true ==
  some [10^24,10^24-12,10,2,9]
#guard trial 9 [pull 4,balance 300,quota,pull 5,balance 400,balance 300,quota] ==
  some [1,6,5,1,1,11,0]
#guard trial 0 [request .transfer [300,2],balance 300] == some [1,2]
#guard trial 9 [request .transferFrom [400,400,9],balance 400,quota] == some [1,10,0]
#guard (trial 11 [request .transferFrom [400,400,11]]).isNone
#guard (trial 8 [pull 4,pull 5]).isNone
#guard (trial 99 [pull 6,pull 5]).isNone
#guard trial 0 [send 1,balance 300,send 1,balance 300,balance 400] == some [1,1,1,0,12]
#guard (trial 0 [send 1,balance 300,send 2]).isNone

-- Target, widths, mode and the exact header schedule are checked separately.
#guard (trial 9 [request .balanceOf [400] 201]).isNone
#guard (trial 9 [request .balanceOf [400] (2^160+200)]).isNone
#guard trial 9 [balance (2^160 - 1)] true == some [0]
#guard (trial 9 [balance (2^160)] true).isNone
#guard (trial 9 [balance (2^256+777)] true).isNone
#guard (trial 9 [request .allowance [2^256+777,300]] true).isNone
#guard (trial 9 [request .allowance [400,2^160]] true).isNone
#guard (trial 9 [request .totalSupply [0]] true).isNone
#guard (trial 9 [balance (2^256+400),pull 1]).isNone
#guard (trial 9 [request .transfer [2^160+400,1]]).isNone
#guard (trial 9 [send (2^256)]).isNone
#guard (trial 9 [pull 1] true).isNone
#guard (trial 9 [balance 400] true []).isNone
#guard (trial 9 [] true [quota.method]).isNone
#guard (trial 9 [balance 400] true [quota.method]).isNone
"""


def check_plans():
    def encode(batch):
        return json.dumps(batch).encode()

    def rejected(batch, fragment):
        try:
            inputs.render(encode(batch))
        except ValueError as exc:
            assert fragment in str(exc), exc
            return
        raise AssertionError(f"accepted invalid forecast {batch}")

    for name in ("Collection", "SharePool"):
        source = lake_build.ROOT / "examples/fixed"
        legacy = (source / f"{name}.requests.json").read_bytes()
        # An independent request can have timestamp 0 even after the constructor.
        assert inputs.parse(legacy) == inputs.parse(encode(dict(json.loads(legacy), sequential=False)))
        raw = (source / f"{name}.sequential.json").read_bytes()
        batch = json.loads(raw)
        lean, sequential = inputs.parse(raw)
        assert sequential is True and len(batch["requests"]) == 3
        assert inputs.parse(encode(dict(batch, sequential=False))) == (lean, False)
        for bad in (0, 1, "true", None, []):
            rejected(dict(batch, sequential=bad), "boolean")
        # Timestamps can coincide. An omitted timestamp defaults to zero.
        for row in batch["requests"]:
            row["timestamp"] = batch["timestamp"]
        assert inputs.render(encode(batch)).count(f"timestamp := {batch['timestamp']}") == 4
        rejected(dict(batch, timestamp=batch["timestamp"] + 1), "requests[0].timestamp")
        del batch["requests"][1]["timestamp"]
        rejected(batch, "requests[1].timestamp")
        batch["requests"][1]["timestamp"] = batch["timestamp"] + 1
        rejected(batch, "requests[2].timestamp")


def regression():
    lines = [f"import {MODULE}", PROGRAM]
    for address in (0, 1, 10):
        lines += [
            f"#guard (prepare {address} [seed 1]).isNone",
            f"#guard (prepare 300 [{{seed 1 with address := {address}}}]).isNone",
        ]
    # Only the exact maximum means infinite allowance.
    for limit in (2**256 - 2, 2**256 - 1):
        after4, after9 = (limit, limit) if limit == 2**256 - 1 else (limit - 4, limit - 9)
        lines.append(f"#guard trial {limit} [pull 4,quota,pull 5,quota,balance 400] == "
                     f"some [1,{after4},1,{after9},1]")
    lines.append("end FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast.Tests")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    check_plans()
    lake_build.build(MODULE, stdout=subprocess.DEVNULL)
    lake_build.run(lake_build.ROOT, "env", "lean", "--trust=0", "--stdin",
                   check=True, input=regression(), text=True)
