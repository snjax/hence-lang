"""Exercise regeneration, manifest matching and checked gas on paired packages."""
import argparse
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fixed_views as views
import fixed_gas
from test_fixed_pair_certificate import GRANTS, TICKETS
from test_fixed_views import priced


def reject(message, fn, *args, **kwargs):
    try:
        fn(*args, **kwargs)
    except ValueError as error:
        if message not in str(error):
            raise
    else:
        raise AssertionError(f"expected rejection for {message}")


def check_frames(out, methods, remote):
    from allowance_fixture import chain, create, encode, hexfile, word
    from test_fixed_funding import bound_transaction, check_trace

    with chain.anvil() as rpc:
        owner, spender, dst = rpc.call("eth_accounts")[:3]
        target = create(rpc, owner, hexfile(out/"runtime.hex"), hexfile(out/"creation.hex"))

        def call(name, actor, args, *, revert=False, answer=""):
            row = methods[name]
            data = row["selector"] + encode(args)
            tx = bound_transaction(actor, target, data, row["frame"])
            assert rpc.query(tx) == (not revert, "0x" + answer)
            if revert:
                trace = rpc.call("debug_traceCall", tx, "latest", {})["structLogs"]
                assert int(str(trace[0]["gas"]), 0) == row["frame"] and trace[-1]["op"] == "REVERT"
            else:
                check_trace(rpc, name, tx, row["frame"], 0)
                if row["view"]:
                    # The queried cell is cold. Both memory appends and the return
                    # have exact prices, so this path should consume the entire cap.
                    trace = rpc.call("debug_traceCall", tx, "latest", {})["structLogs"]
                    assert trace[-1]["op"] == "RETURN" and int(str(trace[-1]["gas"]), 0) == 0
                else:
                    assert rpc.send(tx)["status"] == "0x1"

        call("grant" if remote else "approve", owner, [spender, 10], answer="" if remote else word(1))
        if remote:
            call("spend", spender, [owner, dst, 0])
            call("spend", spender, [owner, dst, 11], revert=True)  # allowance
            call("spend", spender, [owner, dst, 1], revert=True)   # balance
            call("budget", owner, [owner, spender], answer=word(10))
            call("budget", owner, [spender, owner], answer=word(0))
            call("budget", owner, [2**160, spender], revert=True)
            call("budget", owner, [owner, 2**256 - 1], revert=True)


def exercise(folder, name, program, *, remote, cancun):
    path = folder / f"{name}.lean"
    path.write_text(program)
    out = folder / name
    args = path, out, "native"

    def generate(action, **opts):
        return views.generate_package(action, *args, program, mixed_built=True, **opts)

    # Infer once from the trusted source. Every call still regenerates the
    # bytecode, manifest and all proof sources from that unmodified proposal.
    rows = views.propose(views.prelude(path), name)
    with patch.object(views, "propose", return_value=rows):
        stream = StringIO()
        with patch.object(fixed_gas, "parse", wraps=fixed_gas.parse) as parse, redirect_stdout(stream):
            files = views.run("build", *args, expected_calls=100, allow_constructor_suffix=remote, gas=True)
        result = json.loads(stream.getvalue().splitlines()[-1])
        assert result.get("allowConstructorSuffix", False) is remote
        gas = result["gas"]
        assert "FormalEVM.FixedGas.pairActions" in gas["basis"]["tables"]
        assert any("LP.Separate" in line and "PairHistory.Covers" in line for line in gas["conditions"])
        methods = {m["signature"].partition("(")[0]: m for m in gas["methods"]}
        if remote:
            assert list(methods) == ["spend", "budget", "deposit", "grant"]
            assert methods["deposit"]["prediction"] == "PredictedMoves"
            assert "FormalEVM.FixedGas.pairReads" in gas["basis"]["tables"]
            assert methods["budget"]["view"] and methods["budget"]["body"] > 2100
            # A one-unit understatement of the checked frame must not survive export.
            output, inputs, trust = parse.call_args.args
            prefix = "FIXED_GAS "
            line, = (line for line in output.splitlines() if line.startswith(prefix))
            data = json.loads(line[len(prefix):])
            data["pairReads"]["bounds"][0]["frame"] -= 1
            reject("Gas bound does not match", fixed_gas.parse,
                   output.replace(line, prefix + json.dumps(data)), inputs, trust, shared=False)
        else:
            assert list(methods) == ["approve"] and "token" not in gas
        wanted = {m["signature"] for m in methods.values()}
        assert priced("verify", path, out, wanted, "native") == gas
        if cancun:
            check_frames(out, methods, remote)
        files = {k: data for k, data in files.items() if k != "trust.json"}
        expected = files["Expected.lean"]
        boot, code = (bytes.fromhex(files[k + ".hex"]) for k in ("creation", "runtime"))
        assert expected.count(str(list(boot))) == expected.count(str(list(code))) == 1
        assert expected.count("pinnedInit pinnedRuntime") == 4
        assert "pinnedRuntime" not in files["Certificate.lean"]
        inline, binding = views.obligations(views.prelude(path), name, boot, code, remote=remote,
                                            allow_constructor_suffix=remote, inline_images=True)
        assert inline.count(f"{list(boot)} {list(code)}") == 4
        assert files["Request.lean"] == binding
        assert "Batch.PairCertificate " in expected and "Batch.PairHistory.Total " in expected
        assert "Batch.PairNetwork.Deployments " in expected
        assert "Batch.PairHistory.Callbacks " in expected
        assert ("Coverage.NoPeers " in expected) == (not remote)
        assert f"p.allowSuffix = {str(remote).lower()}" in expected
        assert "FixedRequest.certified.total" in files["Request.lean"]
        meta = json.loads(files["assumptions.json"])
        assert meta["totality"] == "PairHistory.Total"
        assert meta["callbacks"] == "PairHistory.Callbacks"
        scope = ["LP.Separate", "PairHistory.Covers"]
        assert set(meta["pairScope"]) == set(scope)
        assert meta["requires"] == scope + (["Coverage.SupportedSeries"] if remote else [])
        if remote:
            assert meta["profile"] == "abi-only" and meta["acknowledgement"] == "true-only"
            assert meta["calls"][0]["signature"] == "transferFrom(address,address,uint256)"
        else:
            assert meta["profile"] == "local" and not meta["staticcalls"] and "calls" not in meta
        for action in ("verify", "renew"):
            assert generate(action) == files
            manifest = out / "assumptions.json"
            manifest.unlink()
            reject("assumptions.json differs", generate, action)
            weakened = dict(meta, requires=meta["requires"][1:])
            manifest.write_text(json.dumps(weakened, sort_keys=True, indent=2) + "\n")
            reject("assumptions.json differs", generate, action)
            manifest.write_text(files["assumptions.json"])
            target = out / "Expected.lean"
            target.write_text(inline)
            assert generate(action) == files | {"Expected.lean": inline}
            corrupt = bytes([code[0] ^ 1]) + code[1:]
            for goal in (inline, expected):
                for altered in (goal.replace("PairHistory.Total", "PairCertificate"),
                                goal.replace(str(list(code)), str(list(corrupt)), 1), goal + "\n"):
                    target.write_text(altered)
                    reject("Expected.lean differs", generate, action)
            target.write_text(expected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cancun", action="store_true", help="also execute at the reported frame limits in Anvil")
    args = parser.parse_args()
    views.build_modules(*views.MIXED, *views.address_modules(TICKETS), "IR.Auto.Batch.PairHistory")
    with TemporaryDirectory() as tmp:
        exercise(Path(tmp), "Tickets", TICKETS, remote=True, cancun=args.cancun)
        exercise(Path(tmp), "Grants", GRANTS, remote=False, cancun=args.cancun)
    print("Checked gas on both pair packages and rejected missing or weakened history requests.")
