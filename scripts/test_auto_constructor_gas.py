"""Check gas-bearing delivery requests against literal Auto deployments."""

from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import auto_constructor_gas
import auto_gas
import auto_parameter
import verify_auto as check
from test_auto import WORK, auto, sample


def replay(folder, name, *, reject=False):
    raw = sample(name)
    data = check.parse(raw)
    folder.mkdir()
    auto.prepare(folder, raw, data)
    init = check.literal(folder, "creation.hex", 49152)
    image = check.checked_image(folder, data)
    abi = (folder / "abi.json").read_bytes()
    fees = auto_gas.limits(image, data["ast"]["contract"]["methods"])
    cost = auto_constructor_gas.limit(data, image, init)
    output = StringIO()
    with patch.object(check, "certify", wraps=check.certify) as cert, redirect_stdout(output):
        bundle = check.audit(folder, raw, data, create=True, gas=True)
    cert.assert_called_once()
    assert bundle == check.evidence(folder, raw, data)
    assert bundle[:2] == (init, image.runtime)
    proof = bundle[2]
    row, = [s for s in output.getvalue().splitlines() if s.startswith("Frame gas  ")]
    report = json.loads(row.removeprefix("Frame gas  "))
    row, = [s for s in output.getvalue().splitlines() if s.startswith("Conformance  ")]
    summary = json.loads(row.removeprefix("Conformance  "))
    assert summary["profile"].endswith("-gas")
    claims = summary["obligations"]
    assert claims["reachableEntries"]["status"] == "open"
    assert claims["creationBudget"]["base"] == cost
    assert claims["fundedOutcome"]["methods"] == report["methods"]
    assert report["creation"]["gas"] == cost
    assert report["methods"] == dict(zip((m["name"] for m in data["ast"]["contract"]["methods"]), fees))
    if name == "Reserve":
        # Omitting --gas suppresses the report, never the stored obligations.
        with patch.object(check, "certify", wraps=check.certify) as cert:
            assert check.audit(folder, raw, data) == bundle
        cert.assert_called_once()
        assert cert.call_args.kwargs["creation_limit"] == cost
        assert cert.call_args.kwargs["fees"] == fees
        path = folder / "AutoProof.lean"
        altered = proof.replace(f" {cost} := verified.creationGas".encode(),
                                f" {cost - 1} := verified.creationGas".encode())
        assert altered != proof
        path.write_bytes(altered)
        try:
            check.evidence(folder, raw, data)
        except ValueError as error:
            if "proof differs" not in str(error):
                raise
        else:
            raise AssertionError("altered proof was accepted")
        finally:
            path.write_bytes(proof)
    print(name, cost, flush=True)
    if reject:
        try:
            check.certify(raw, init, image.runtime, abi, proof, batch=auto_parameter.batch(data),
                          fees=fees, creation_limit=cost - 1)
        except SystemExit as error:
            text = str(error)
            if "mismatch" not in text.lower() or "creationBound" not in text or "Request.lean" not in text:
                raise
        else:
            raise AssertionError("an incorrect creation price was accepted")
        print(name, "altered gas rejected by Lean", flush=True)


def main():
    WORK.mkdir(exist_ok=True)
    check.dependencies("Hence.IR.Auto.FrameGas", "Hence.IR.Auto.ConstructorGas",
                       "Hence.IR.Auto.CreationGas")
    with TemporaryDirectory(dir=WORK) as tmp:
        for name in ("Reserve", "Guardian", "Grant", "SharedGrant", "Funded", "Initial"):
            replay(Path(tmp) / name, name, reject=name in ("Reserve", "Guardian", "Grant"))


if __name__ == "__main__":
    main()
