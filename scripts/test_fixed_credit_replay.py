"""Replay a Token deployment and its mutations with Lean --trust=0.

    python3 -B scripts/test_fixed_credit_replay.py .work/Token1
"""
import argparse
from pathlib import Path
import re

import fixed_views as v


def replace_once(text, before, after):
    if text.count(before) != 1:
        raise AssertionError(f"expected one occurrence of {before!r}")
    return text.replace(before, after)


def check(package):
    # Reconstruct the statement from local DSL and literal bytes. No stored
    # manifest, hash, trust report or original Request.lean decides acceptance.
    source = (v.fixed.ROOT / "examples/fixed/Token.lean").read_text()
    certificate = (package / "Certificate.lean").read_text()
    boot, code = (v._image(package, key) for key in ("creation", "runtime"))
    abi = (package / "abi.json").read_text()

    def replay(program=source, proof=certificate, image=boot):
        expected, binding = v.obligations(v._prelude("Token", program), "Token", image, code,
                                          allow_constructor_suffix=v._suffix_hint(image))
        return v.replay({"Expected.lean": expected, "Request.lean": binding, "Certificate.lean": proof,
                         "creation.hex": image.hex(), "runtime.hex": code.hex(), "abi.json": abi},
                        "native")

    report = replay()
    assert report["theorem"] == "FormalEVM.Request.delivered"
    print("Token deployment, methods and scoped histories accepted", flush=True)

    def reject(label, reason, **changes):
        try:
            replay(**changes)
        except SystemExit as exc:
            # Only the constructor proof may fail. In particular a broken
            # mutant DSL (Expected.lean) or a stale Request cannot pass.
            message = str(exc)
            errors = re.findall(r"(\w+\.lean):(\d+):\d+: error", message)
            lines = changes.get("proof", certificate).splitlines()
            if reason not in message or not errors or any(
                    module != "Certificate.lean" or not lines[int(n)-1].strip().startswith(
                        ("verify_constructor_core", "finish ")) for module, n in errors):
                raise
            print(f"Rejected {label} in constructor proof", flush=True)
        else:
            raise AssertionError(f"accepted {label}")

    credit = "singleBalance msg.sender initial"
    if credit not in source:
        credit = "fun owner => if owner = msg.sender then initial else 0"
    mismatch = "AddressTail.succeedCredited"
    reject("wrong recipient", mismatch,
           program=replace_once(source, credit, credit.replace("msg.sender", "msg.self")))
    reject("extra balance", mismatch, program=replace_once(source, credit,
           "fun owner => if owner = msg.sender then initial else if owner = 17 then 1 else 0"))
    reject("nonempty allowance", "omega could not prove the goal",
           program=replace_once(source, "supply := initial,",
               "supply := initial, limits := fun x y => if x = msg.sender ∧ y = 17 then 1 else 0,"))

    # Mutate only the constructor's PUSH1 1; CALLER; ADD; SSTORE sequence.
    # Update both copies of boot so no stale byte literal causes rejection.
    def changed_store(store):
        assert boot.endswith(code)
        image = replace_once(boot[:-len(code)], bytes.fromhex("6001330155"), bytes.fromhex(store)) + code
        return image, replace_once(certificate, str(list(boot)), str(list(image)))

    # A consistent but displaced plan must still fail against the DSL layout.
    image, proof = changed_store("6002330155")
    proof = replace_once(proof, "credit := some (1, .arg 0)", "credit := some (2, .arg 0)")
    reject("shifted plan and bytecode", mismatch, proof=proof, image=image)

    image, proof = changed_store("6001300155")
    reject("ADDRESS instead of CALLER", "Timed.checked boot code creationPlan = true",
           proof=proof, image=image)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    check(parser.parse_args().package)
