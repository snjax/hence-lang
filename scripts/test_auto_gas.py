"""Replay complete Auto frame limits, including false numbers and ABI gates."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

import auto_gas
import lake_build
import verify_auto as check
from auto_proof import generate
from test_auto import WORK, auto, sample
from test_auto_grouped import MIXED
from test_auto_routing import source
from test_auto_uniform import SCALE, TYPED


def coverage():
    # Distinct dispatcher strategies share one proof generator.
    yield "linear", TYPED, "linear"
    yield "compact", sample("Reserve"), "compact"
    yield "grouped", MIXED, "grouped"
    yield "preload", SCALE, None
    yield "indexed", source(7), "high"


def replay(raw, folder, router, label):
    parsed = check.parse(raw)
    folder.mkdir()
    auto.prepare(folder, raw, parsed, router=router)
    image = check.checked_image(folder, parsed)
    if label == "preload":
        assert image.preload
    elif label == "indexed":
        assert image.mode not in ("linear", "compact", "grouped", "fused", "local")
    else:
        assert image.mode == label
    init = check.literal(folder, "creation.hex", 49152)
    methods = parsed["ast"]["contract"]["methods"]
    fees = auto_gas.limits(image, methods)
    path = folder / "Arm.lean"

    def run(limits, reject=False):
        parts = generate(raw, parsed, image, init, fees=limits)
        path.write_text("\n".join(parts) + "\n")
        proc = lake_build.run(check.ROOT, "env", "lean", "--trust=0", str(path),
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if reject:
            assert proc.returncode and "decide" in proc.stdout and "false" in proc.stdout, proc.stdout
        elif proc.returncode:
            raise AssertionError(proc.stdout)

    run(fees)
    print(label, fees, flush=True)
    if label == "compact":
        # Keep all bytes and the model fixed. Only the claim becomes false.
        run([1, *fees[1:]], reject=True)
        print("Insufficient method limit rejected", flush=True)


def main():
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        for label, raw, router in coverage():
            replay(raw, Path(tmp) / label, router, label)


if __name__ == "__main__":
    main()
