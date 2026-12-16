"""Regenerate and kernel-check a mixed deployment and method certificate.

This test does not produce a history certificate or a deployable package.
"""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_views as v
import fixed_pair_certificate as pairs
from test_pair_replay import SMALL as TICKETS


def compile_methods(path, trust, *, expected_calls=100, allow_constructor_suffix=False):
    source = v.prelude(path)
    plan, getters, updates, methods, abi, remotes, sends, _ = v.propose(source, path.stem)
    plan = dict(plan, allow_suffix=allow_constructor_suffix)
    image = v.fixed_update_image.compile_runtime(
        updates, getters=getters, methods=methods, order=list(methods),
        remotes=list(v.fixed_remote.plans(remotes)), sends=sends, expected_calls=expected_calls,
        creation_plan=plan)
    ids = pairs.indices(methods, getters, updates)
    typed = any(row.get("ack") for row in updates.rows.values())
    boot, certificate = v.certificate(path.stem, plan, image, trust, methods, remotes,
                                      sends, typed, pairs=ids)
    expected, binding = pairs.obligations(source, path.stem, boot, image.code,
                                          allow_constructor_suffix=allow_constructor_suffix)
    files = {"Expected.lean": expected, "Certificate.lean": certificate, "Request.lean": binding,
             "creation.hex": boot.hex(), "runtime.hex": image.code.hex(), "abi.json": json.dumps(abi)}
    return files, ids, len(methods)


def check(path, count, ids, *, allow_constructor_suffix=False):
    files, actual_ids, actual_count = compile_methods(
        path, "native", allow_constructor_suffix=allow_constructor_suffix)
    assert (actual_ids, actual_count) == (ids, count)
    report = v.replay(files, "native")
    assert all(item["provider"] == "native_decide" for item in report["additional"])
    print(f"{path.stem} deployment and {count} methods checked, "
          f"{len(report['additional'])} native facts. Histories excluded.", flush=True)
    return files


def reject(files, program, module, reason, *, allow_constructor_suffix=False):
    # Keep the certificate and both byte strings fixed. Only regenerate the
    # independent statement and require it to fail in the intended obligation.
    wrong = files.copy()
    wrong["Expected.lean"], wrong["Request.lean"] = pairs.obligations(
        v._prelude("Tickets", program), "Tickets", bytes.fromhex(files["creation.hex"]),
        bytes.fromhex(files["runtime.hex"]), allow_constructor_suffix=allow_constructor_suffix)
    try:
        v.replay(wrong, "native")
    except SystemExit as exc:
        if f"{module}.lean:" not in str(exc) or reason not in str(exc):
            raise
    else:
        raise AssertionError(f"changed request accepted in {module}")


# Empty read and peer groups. Even a one-endpoint contract must have a
# complete partition and a checked initial state.
GRANTS = """import FormalEVM.DSL.Fixed.Balances
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Grants (s, msg) {
  state supply : Nat
  state limits : Nat[address, address]
  state shares : Nat[address]
  invariant sumsTo s.shares s.supply
  constructor() => return {}
  external approve(spender : address, n : uint256) : bool =>
    update s { limits[msg.sender, spender] = n }
}
"""


def main():
    pool = Path(v.fixed.ROOT) / "examples/fixed/SharePool.lean"
    v.build_modules(*v.MIXED, *v.address_modules(pool.read_text()), "IR.Auto.Batch.PairCertificate")
    check(pool, 13, ([2], [4, 5]))
    with TemporaryDirectory() as tmp:
        # Tickets declares the pair table first, interleaves a peer call with
        # void writes, debits even the maximum allowance, and emits no events.
        tickets = Path(tmp) / "Tickets.lean"
        tickets.write_text(TICKETS)
        files = check(tickets, 4, ([1], [0, 3]), allow_constructor_suffix=True)
        reject(files, TICKETS, "Request", "creationPlan.allowSuffix = false")
        reversed_grant = TICKETS.replace("permits[msg.sender, delegate]", "permits[delegate, msg.sender]")
        reject(files, reversed_grant, "Certificate", "PairWrites.Implements", allow_constructor_suffix=True)
        grants = Path(tmp) / "Grants.lean"
        grants.write_text(GRANTS)
        check(grants, 1, ([], [0]))


if __name__ == "__main__":
    main()
