"""Isolate direct entry on the 47-request Token profile, including CLI certification and verification."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import token_profiles as profiles
from fixed_pair_certificate import direct
from run import hexfile

bench = profiles.bench
OUT = bench.OUT / "direct"


def measure(root):
    baseline = json.loads((profiles.STRICT / "inputs.json").read_bytes())
    assert bench.toolchain.activate() == baseline["tools"]
    cases, weights = profiles.training()
    # Match p03 in the ordinary sweep: exact per-method counts and an
    # estimated 20% zero-transfer rate. Replay *all* requests on each image.
    profile = (len(cases), 20, "self1")
    assert sum(weights["self1"].values()) == len(cases) == 47
    paths, facts = [], {}
    for name, local in (("baseline", False), ("candidate", True)):
        folder = root / name
        profiles.certify(folder, profile, weights, direct=local)
        path = folder / "package"
        init, rt = (hexfile(path / (k + ".hex")) for k in ("creation", "runtime"))
        assert direct(rt) == local and init.endswith(rt)
        facts[name] = profiles.check_package(folder, init, rt, baseline)
        paths.append(path)
    # compare_profiles runs hence.py verify independently on both packages,
    # checks constructor tails, STATICCALL, logs, returns and state after calls.
    output = bench.compare_profiles(*paths)
    report = json.loads(output["inputs.json"])
    assert all(report[k] == baseline[k] for k in ("abi", "history_sha256", "source_sha256", "assumptions_sha256"))
    report.update(expected_calls=profile[0], zero_transfer_percent=profile[1], weights=weights[profile[2]])
    for key, meta in facts.items():
        image = report["images"][key]
        assert all(image[k] == meta[k] for k in ("creation_sha256", "runtime_sha256", "trust_sha256"))
        image.update(meta, direct_entry=key == "candidate")
    output["inputs.json"] = json.dumps(report, indent=2, sort_keys=True) + "\n"
    return output


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    if not __debug__:
        p.error("enable assertions")
    args = p.parse_args()
    with TemporaryDirectory() as folder:
        output = measure(Path(folder))
    print(output["gas.tsv"], end="")
    for name, data in output.items():
        if args.write:
            OUT.mkdir(exist_ok=True)
            (OUT / name).write_text(data)
        else:
            assert (OUT / name).read_text() == data, name


if __name__ == "__main__":
    main()
