"""Replay a Fixed client against a pinned ERC20 and reject mismatched artifacts."""
import json
import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_certify
import fixed_funding as fuel
import fixed_token_link as token
import fixed_views as views
from test_market import rejected


def check_delivery(proof, delivery, scope):
    assert "Remote.TotalImage.scanned" in proof
    statement = proof.split(f"def {delivery} : Prop :=", 1)[1].split("#eval IO.println", 1)[0]
    for clause in ("Timed.TotalWithCatalog", "TokenPeer.Installed", "Token.Implements",
                   "TokenPeer.Effects", "Remote.Local.Serves", "Timed.BoundTokenEffects",
                   "Timed.BoundTokenValues"):
        assert clause in statement, clause
    assert f"{scope}.certified.tokenValues effects uses" in proof
    assert f"theorem delivered : {delivery} := TokenLink.verified" in proof


def typed_link(folder, client, init, code):
    # Exercise the in-place extension and an independently scoped link on
    # exactly the same images. A local error coexists with real ERC20 calls.
    source = folder / client.name
    source.write_text(client.read_text().replace("  constructor", "  error Limit(uint256)\n  constructor")
                      .replace("  external collect", """  external cap(n : uint256) => do
    require (n ≤ 10) else Limit(n)
    update s { last = n }
  external collect"""))
    joint = folder / "roles"
    fixed_certify.certify(source, joint, None, trust="native", tokens=["token"])
    files = {p.name: p.read_text() for p in (joint / "package").iterdir()}
    abi = json.loads(files["abi.json"])
    assert [e for e in abi if e["type"] == "error"] == [
        {"type": "error", "name": "Limit", "inputs": [{"name": "", "type": "uint256"}]}]
    assert "FixedRequest.abi.jsonWithErrors (declared_errors Collection)" in (joint / "RoleLink.lean").read_text()
    item = source.read_text(), source.stem, files
    proof, _ = token.replay(item, init, code, "native")
    check_delivery(proof, "Delivery", "Client")
    assert "Client.abi.jsonWithErrors (declared_errors ClientDSL.Collection)" in proof

    files["abi.json"] = json.dumps([e for e in abi if e["type"] != "error"])
    rejected(lambda: token.replay(item, init, code, "native"), "ABI differs from the independent specification")


def run(folder):
    base = views.fixed.ROOT / "examples/fixed"
    client = base / "Collection.lean"
    package = folder / client.stem
    files = views.run("build", client, package, "native")
    out = folder / "Linked.lean"
    token.link(client, package, out, trust="native", funded=True)
    # Collection has both a balanceOf read and an ordered transferFrom.
    check_delivery(out.read_text(), "Delivery", "Client")
    assert '#eval IO.println ("ABI " ++ Client.abi.json.compress)' in out.read_text()
    report = json.loads(out.with_suffix(".lean.trust.json").read_text())
    table = fuel.proposal(client.read_text(), client.stem, files)
    for names, costs in table:
        assert len(names) == len(costs) == 1
        assert json.dumps(names) in out.read_text()
        assert f"= some {costs}" in out.read_text()
    assert "funded [" in out.read_text()
    assert report["policy"] == "native"
    assert any("TokenLink.serves." in x["name"] for x in report["additional"])
    assert {x["name"].split(".")[1] for x in report["additional"]} == {"Client", "TokenLink"}
    item = client.read_text(), client.stem, files
    init = token.literal(token.DEFAULT / "token.creation.hex")
    code = token.literal(token.DEFAULT / "token.runtime.hex")
    typed_link(folder, client, init, code)

    def reject(label, data, boot, image, reason, budget=None):
        try:
            token.replay(data, boot, image, "native", budget)
        except SystemExit as exc:
            if "Certificate.lean:" not in str(exc) or reason not in str(exc):
                raise
        else:
            raise AssertionError(f"accepted {label}")
        print(f"Lean rejected {label}")

    (reads, costs), (moves, limits) = table
    reject("one gas removed from a transfer", item, init, code, "false",
           [(reads, costs), (moves, [limits[0] - 1])])
    reject("omitted read", item, init, code, "false", [([], []), (moves, limits)])
    reject("changed runtime", item, init, [*code[:-1], code[-1] ^ 1], "type mismatch")
    reject("external opcode after STOP", item, init, [*code, 0x00, 0xfa], "Coverage.localOnly")
    reject("changed creation", item, [init[0] ^ 1, *init[1:]], code, "type mismatch")
    other = base / "CountCache.lean"
    files = views.run("build", other, folder / other.stem, "native")
    reject("count() on the ERC20", (other.read_text(), other.stem, files), init, code, "false")

    # No hand-written postcondition or outgoing list. Both payments use the
    # same token, so the proof must thread the first token state into the next.
    auto = folder / "inferred"
    subprocess.run([sys.executable, "-B", base.parents[1] / "scripts/hence_alpha.py", "certify",
                    base / "BatchPay.lean", auto, "--engine", "fixed", "--link-token", "--funded",
                    "--trust", "native"], check=True, cwd=base.parents[1])
    inferred = (auto / "TokenLink.lean").read_text()
    check_delivery(inferred, "TokenDelivery", "FixedRequest")
    assert '#eval IO.println ("ABI " ++ FixedRequest.abi.json.compress)' in inferred
    assert "Timed.Calls.moveCosts" in inferred and "Timed.Calls.moveSchedule" in inferred
    if os.environ.get("FIXED_ANVIL") == "1":
        subprocess.run([sys.executable, "-B", base.parents[1] / "scripts/test_fixed_funding.py", auto],
                       check=True, cwd=base.parents[1])
    assert "verify_token_actions _root_.BatchPay.methods" in inferred
    assert not list(auto.glob("Sends*.lean"))
    assert json.loads((auto / "TokenLink.lean.trust.json").read_text())["policy"] == "native"


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        run(Path(tmp))
