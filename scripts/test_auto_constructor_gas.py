"""Check gas-bearing delivery requests against literal Auto deployments."""

from pathlib import Path
from tempfile import TemporaryDirectory

import auto_constructor_gas
import auto_gas
import auto_parameter
import verify_auto as check
from auto_proof import generate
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
    proof = ("\n".join(generate(raw, data, image, init, fees=fees)) + "\n").encode()

    def certify(gas):
        check.certify(raw, init, image.runtime, abi, proof, batch=auto_parameter.batch(data),
                      fees=fees, creation=gas)

    certify(cost)
    print(name, cost, flush=True)
    if reject:
        try:
            certify(cost - 1)
        except SystemExit as error:
            text = str(error)
            if "decide" not in text or "false" not in text or "Request.lean" not in text:
                raise
        else:
            raise AssertionError("an incorrect creation price was accepted")
        print(name, "altered gas rejected by Lean", flush=True)


def main():
    WORK.mkdir(exist_ok=True)
    check.dependencies("FormalEVM.IR.Auto.FrameGas", "FormalEVM.IR.Auto.ConstructorGas",
                       "FormalEVM.IR.Auto.CreationGas")
    with TemporaryDirectory(dir=WORK) as tmp:
        for name in ("Reserve", "Guardian", "Grant", "SharedGrant", "Funded", "Initial"):
            replay(Path(tmp) / name, name, reject=name in ("Reserve", "Guardian", "Grant"))


if __name__ == "__main__":
    main()
