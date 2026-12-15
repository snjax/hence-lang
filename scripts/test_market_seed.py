"""Recheck relocated first issuance and reject jointly regenerated corrupt paths."""
import re
import subprocess

import market_find
import market_replay as replay
import market_seed as seed
from test_market_liquidity_entry import variant


def certificate(source, plan, code, at):
    text = "\n".join([f"import {seed.MODULE}", replay.prelude(source, plan, code, at),
                      market_find.generate(plan, code, at), seed.generate(plan, code, at),
                      f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {seed.claim(at)} := seed
end FormalEVM.Request
"""])
    return replay.auto_trust.instrument(text, "native", ("Candidate",))[0]


def main():
    replay.lake_build.build(seed.MODULE, replay.MODULE, replay.BOOT)
    base = replay.DEFAULT.read_text()
    sources = base, variant(base)
    sites = set()
    for source, plan in zip(sources, replay.market.trade_plans(sources), strict=True):
        code, at, _ = replay.market.link_runtime(plan)
        sites.add(at["registry"])
        try:
            report = replay.audit(replay.check(certificate(source, plan, code, at)))
        except subprocess.CalledProcessError as err:
            raise AssertionError(err.stdout + err.stderr) from err
        names = {item["name"].split(".")[2] for item in report["additional"]}
        assert {"seed", "seedStart", "seedWrites", "factoryLookup"} <= names
    assert len(sites) == 2

    # Each altered plain region is proved from its new bytes. The interfaces
    # between regions must still enforce the token slot, argument and reply.
    bad = bytearray(code)
    slot = at["acquireFirst"] + 7
    assert bad[slot] == 0x5f
    bad[slot] = 0x34
    match = at["registry"] + 2
    assert bad[match] == 0x18
    bad[match] = 0x17
    amt = bad.index(bytes.fromhex("602435"), at["registry"], at["more"]) + 1
    bad[amt] = 68
    proof = certificate(source, plan, bytes(bad), at)
    try:
        replay.check(proof)
    except subprocess.CalledProcessError as err:
        output = err.stdout + err.stderr
        errors = re.findall(r"Settlement\.lean:(\d+):\d+: error: ([^\n]+)", output)
        assert errors and not any("timeout" in msg for _, msg in errors), output
        lines = proof.splitlines()
        failed = {next(s.split()[1] for s in reversed(lines[:int(n)]) if s.startswith("theorem "))
                  for n, _ in errors}
        assert failed == {"seedStart", "seedWrites", "seed"}, (failed, output)
    else:
        raise AssertionError("accepted altered LP slot, registry check or amount")
    print("Verified seed issuance to collect on two layouts and rejected three mutations")


if __name__ == "__main__":
    main()
