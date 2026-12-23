"""Change Market semantics, record both deployments and recheck the linked binaries."""
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import lake_build
import service_receipts
import verify_market as market
from protocol_package import ROOT
from test_hence_gas import hence
from test_hence_market import edits


def forecast_inputs(files):
    """Check a nonempty forecast domain and refusal boundaries on the supplied program."""
    proof = """import Hence.Market.NetworkForecast
namespace Hence.Request
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
""" + market.source_literals(files) + """
end Hence.Request

namespace Hence.TestLocalForecast
open Market.Replay World World.Execution IR.Auto.ServiceReplay

private def state : State :=
  {ledger := {state := {}, balance := fun _ => 0, code := fun _ => []}}

private def supply : Request where
  frame := ⟨100,100,60,0,EVM.write 4 0x18160ddd,2942,false⟩

private def transfer (n : Nat) : Request where
  frame := ⟨100,100,60,0,EVM.write 4 0xa9059cbb ++ EVM.write 32 75 ++ EVM.write 32 n,76115,false⟩

private def approve (spender : Nat) : Request where
  frame := ⟨100,100,60,0,EVM.write 4 0x095ea7b3 ++ EVM.write 32 spender ++ EVM.write 32 4,76115,false⟩

private def examples (p : DSL.Service.Program) : Bool := Id.run do
  let accepted := localEntry p [] 100 state
  let view := some (Role.getter .totalSupply)
  let write := some (Role.update .transfer)
  let update := some (Role.update .approve)
  let prior := localEntry p [(approve 75).frame] 100 state
  let forecast := predictLocal p DSL.empty state
  return accepted supply view 2942 &&
    !accepted supply none 2942 &&
    !accepted supply (some (.liquidity .issue)) 2942 &&
    !accepted {supply with frame.gas := 2941} view 2942 &&
    !accepted {supply with frame.data := [1,2,3]} view 2942 &&
    !accepted {supply with frame.owner := 120} view 2942 &&
    forecast supply.frame == some (.returned (EVM.write 32 0)) &&
    forecast supply.frame != some (.returned (EVM.write 32 1)) &&
    !accepted (approve 75) update 76115 &&
    prior (approve 75) update 76115 &&
    !prior (approve 76) update 76115 &&
    accepted (transfer 1) write 76115 &&
    forecast (transfer 1).frame == some (.reverted []) &&
    forecast (transfer 0).frame == some (.returned (EVM.write 32 1)) &&
    forecast {(transfer 0).frame with readOnly := true} == some .exception

#guard match DSL.Service.parse Request.actions (DSL.Exchange.Full.dependencies Request.shares Request.base) with
       | .ok p => examples p
       | .error _ => false

end Hence.TestLocalForecast
"""
    lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin", input=proof, text=True, check=True)


def main():
    if not __debug__:
        raise ValueError("requires assertions")
    # The hint must skip PUSH data and fall back to the original entry conditions
    # when delegation or a large allocation prevents discharging them globally.
    candidate = service_receipts.funding_candidate
    assert candidate([(b"", bytes([0x60, 0xf4]))], {"x": 2**256 - 1})
    assert not candidate([(b"", bytes([0x60, 0xf4, 0xf4]))], {"x": 1})
    assert not candidate([(b"", b"")], {"x": 2**256 - 1, "y": 1})
    claim, _ = service_receipts.histories("origins", False, "args")
    assert " ∧ (ServiceRoots.Prefixes" in claim and " → Market.Replay.LocalAfterPrefixes" in claim
    assert "Market.Replay.Funded" not in claim
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        source, package, history = work / "src", work / "pkg", work / "history"
        source.mkdir()
        files = edits(market.read(ROOT / "examples/historical", market.SOURCES))
        for name, content in files.items():
            (source / name).write_bytes(content)
        # Record from untrusted output first. The public CLI will independently
        # compile the sources again and check both images against the recording.
        market.compile_images(files, export=True)
        for name in market.IMAGES:
            (work / name).write_bytes(files[name])
        subprocess.run([sys.executable, "-B", ROOT / "bench/v1_market_history.py",
                        "--package", work, "--minimum-initial", "7000000001",
                        "--output", history], check=True, cwd=work)
        report = hence(work, "build", source, package, "--engine", "market-slices", "--trust", "native",
                     "--replay", history, "--compare")
        for name in market.IMAGES:
            assert (package / name).read_bytes() == files[name]
        assert report["scope"] == "market-linked-slices"
        replay = report["replay"]
        assert replay["certificateSHA256"] == report["trust"]["sourceProofSHA256"]
        assert (replay["transactions"], replay["nested"]) == (173, 188)
        assert report["coverage"]["networks"]["requests"] == "arbitrary"
        universal = replay["serviceNetwork"]["interleaved"]["universal"]
        assert universal["theorem"] == "Market.Replay.Universal"
        assert universal["tokens"] == ["tokenA", "tokenB"]
        assert universal["admission"] == dict(theorem="ServiceRoots.Decides",
            check="ServiceRoots.admission", workloadAccepted=True, inputs=168,
            checkedInputs="Market.Replay.CheckedInputs")
        assert universal["prefixes"] == dict(theorem="ServiceRoots.Prefixes", inspect="ServiceRoots.inspect",
                                              requests="all finite lists", stop="ServiceRoots.Blocked")
        assert universal["localForecast"] == dict(
            theorem="Market.Replay.LocalAfterPrefixes", roles=["getter", "update"],
            inputs=["Market.Replay.poolKeys", "Market.Replay.Witness.localCheck"],
            prediction="Market.Replay.predictLocal", result="exact exit, no child calls",
            allowanceKeys="verified pool footprint")
        forecast_inputs(files)
        networks = report["coverage"]["networks"]
        assert "Exchange.Ambient.Valid" in networks["inputs"]
        assert networks["funded"] == dict(theorem="Market.Replay.FundedDeployments",
                                           inputs=["Request.payable", "directEntry", "Coverage.Ordinary"],
                                           additional=["Funds.total < EVM.modulus", "Funds.noDelegate"])
        assert universal["funded"] == dict(theorem="Market.Replay.Funded", conditions="coverage.networks.funded",
                                           checked="Market.Replay.fundingCheck", balances="afterCreatePrefix")
        assert any(".networkDelivery." in item["name"] and "fundingCheck" in item["claim"]
                   for item in report["trust"]["additional"])
        book = replay["serviceNetwork"]["interleaved"]["book"]
        assert book["theorem"] == "Market.Replay.Book.Certified"
        assert book["workloadAccepted"] and not book["conflictFallback"]
        assert any(".networkDelivery." in item["name"] and "Book.check" in item["claim"]
                   for item in report["trust"]["additional"])
        policy = replay["serviceNetwork"]["interleaved"]["projection"]
        assert policy["theorem"] == "Market.Replay.Automatic" and policy["inputs"] == 168
        comparison = replay["comparison"]
        assert comparison["differences"] == [172, 173]
        assert comparison["deploy"]["count"] == 5 and comparison["calls"]["count"] == 166
        print("Changed issuance threshold checked against new receipts. V1 comparison stops before 172.")


if __name__ == "__main__":
    main()
