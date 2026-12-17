"""Exercise certify --token on mixed pair storage, with and without a request scope."""
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from test_fixed_certify import ROOT, check
from test_pair_replay import SMALL as TICKETS


FLAGS = ["--engine", "fixed", "--trust", "native", "--expected-calls", "100"]


def certify(folder, source, fields, *, scope=None, suffix=False, distinct=()):
    out = folder / source.stem
    args = ["certify", source, out, *FLAGS]
    for field in fields:
        args.extend(["--token", field])
    for left, right in distinct:
        args.extend(["--distinct", left, right])
    if scope is not None:
        args.extend(["--pair-scope", scope])
    if suffix:
        args.append("--allow-constructor-suffix")
    check(args)

    assert {p.name for p in out.iterdir()} == {"package", "RoleLink.lean", "RoleLink.lean.trust.json"}
    package = out / "package"
    meta = json.loads((package / "assumptions.json").read_bytes())
    assert meta["profile"] == "abi-only"
    assert meta["requires"] == ["LP.Separate", "PairHistory.Covers", "Coverage.SupportedSeries"]
    proof = (out / "RoleLink.lean").read_bytes()
    report = json.loads((out / "RoleLink.lean.trust.json").read_bytes())
    assert report["policy"] == "native" and report["sourceProofSHA256"] == sha256(proof).hexdigest()
    facts = report["additional"]
    assert {f["provider"] for f in facts} == {"native_decide"}
    assert {f["name"].split(".")[1] for f in facts} == {"FixedRequest", "RoleLink"}
    role_facts = {f["name"].split(".")[2] for f in facts if f["name"].startswith("FormalEVM.RoleLink.")}
    expected = {"scanned", "catalog", *(f"effects{i}" for i in range(len(fields)))}
    if scope is not None:
        expected.add("covered")
    assert role_facts == expected

    text = proof.decode()
    statement = text.split("def RoleDelivery : Prop :=", 1)[1].split("#eval", 1)[0]
    boot, code = (list(bytes.fromhex((package / f"{k}.hex").read_text())) for k in ("creation", "runtime"))
    dsl = "_root_." + source.stem
    assert f"def clientBoot : Bytes := {boot}" in text
    assert f"def clientRuntime : Bytes := {code}" in text
    inputs = (f"clientBoot clientRuntime p {dsl}.init FixedRequest.slots FixedRequest.pairBase FixedRequest.condition "
              f"router FixedRequest.events {dsl}.methods gs reads writes")
    statement = " ".join(statement.split())
    assert f"Batch.PairCertificate {inputs} ∧" in statement
    assert f"p.allowSuffix = {str(suffix).lower()} ∧" in statement
    assert f"FixedPeers targets {dsl}.methods ∧" in statement
    assert f"Routes roles targets {dsl}.methods ∧" in statement
    targets = ", ".join("s." + field for field in fields)
    assert f"def targets (s : {dsl}.State) : List Nat := [{targets}]" in text
    for name, part in (("tokenInit", "creation"), ("tokenBody", "runtime")):
        data = (ROOT / f"backend/token.{part}.hex").read_text().strip().removeprefix("0x")
        assert f"def {name} : Bytes := {list(bytes.fromhex(data))}" in text
    assert "def images := [" + ", ".join("tokenBody" for _ in fields) + "]" in text
    assert "TokenPeer.Installed tokenInit tokenBody ∧ Token.Implements tokenBody ∧" in statement
    for i, field in enumerate(fields):
        assert f"def role{i} := infer_role {dsl}.State.{field} from addresses with requests" in text
        assert f"TokenPeer.Effects role{i} tokenBody ∧" in statement
    assert "Remote.Supplies roles images ∧" in statement
    assert statement.count("Timed.DeployedApart ") == len(distinct)
    for left, right in distinct:
        assert (f"Timed.DeployedApart clientBoot clientRuntime p {dsl}.init {dsl}.State.{left} "
                f"{dsl}.State.{right} ∧") in statement
    assert f"(∀ d ∈ {dsl}.methods, Dialogue.Ordered d) ∧" in statement
    assert f"Batch.PairHistory.DialogueSeries {inputs} targets images ∧" in statement
    assert f"Batch.PairHistory.RoleCallbacks {inputs} targets images ∧" in statement
    assert statement.endswith(f"Batch.PairHistory.WithRoles {inputs} targets images")
    assert "theorem delivered : RoleDelivery := RoleLink.verified" in text
    if scope is None:
        assert "Batch.PairScope.Covered" not in statement and "scopeInputs" not in text
    else:
        assert f"Batch.PairScope.Covered {dsl}.methods reads writes scopeInputs ∧" in statement
        rows = json.loads(scope.read_text())
        literals = [f"⟨{int(r['from'], 16)}, 0, {list(bytes.fromhex(r['data'][2:]))}⟩" for r in rows]
        declaration = "def scopeInputs : List PairScope.Request := [ " + ", ".join(literals) + "]"
        assert declaration in " ".join(text.split())
    print(f"{source.stem} checked {fields}, request scope {scope is not None}", flush=True)


def reject(folder, source, error, *flags):
    out = folder / "rejected"
    check(["certify", source, out, *FLAGS, *flags], error)
    assert not out.exists()
    print(f"{source.stem} rejected {flags}", flush=True)


def main():
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        tickets = folder / "Tickets.lean"
        tickets.write_text(TICKETS)
        pool = ROOT / "examples/fixed/SharePool.lean"
        scope = pool.with_suffix(".calls.json")
        reject(folder, tickets, "supply a unique field", "--token", "asset", "--token", "asset")
        reject(folder, pool, "--funded requires", "--funded")
        certify(folder, tickets, ["asset"], suffix=True)
        # Verify that even a well-typed state field cannot count as an unused role.
        reject(folder, tickets, "unused external role", "--token", "asset", "--token", "issued")
        # The arguments and the role still match, but the callee selector does not.
        receipt = folder / "Receipt.lean"
        receipt.write_text(TICKETS.replace("contract Tickets", "contract Receipt")
                           .replace("transferFrom(", "moveFrom("))
        reject(folder, receipt, "ERC20 ABI mismatch at asset", "--token", "asset")
        # Reversing fields is valid, but a scope never substitutes for a missing target.
        certify(folder, pool, ["coinY", "coinX"], scope=scope, distinct=[("coinY", "coinX")])
        reject(folder, pool, "an external address field is missing", "--token", "coinX", "--pair-scope", scope)
        unchecked = folder / "Unchecked.lean"
        unchecked.write_text(pool.read_text().replace("contract SharePool", "contract Unchecked")
                             .replace("    require (token ≠ other)\n", ""))
        reject(folder, unchecked, "could not verify --distinct coinX coinY", "--token", "coinX", "--token", "coinY",
               "--distinct", "coinX", "coinY")


if __name__ == "__main__":
    main()
