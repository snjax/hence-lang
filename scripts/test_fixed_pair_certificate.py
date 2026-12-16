"""Regenerate and kernel-check a mixed deployment and method certificate.

This test does not produce a history certificate or a deployable package.
"""
import json
from pathlib import Path

import fixed_views as v
import fixed_pair_certificate as pairs


def compile_methods(path, trust, *, expected_calls=100):
    source = v.prelude(path)
    plan, getters, updates, methods, abi, remotes, sends, _ = v.propose(source, path.stem)
    image = v.fixed_update_image.compile_runtime(
        updates, getters=getters, methods=methods, order=list(methods),
        remotes=list(v.fixed_remote.plans(remotes)), sends=sends, expected_calls=expected_calls,
        creation_plan=plan)
    ids = pairs.indices(methods, getters, updates)
    typed = any(row.get("ack") for row in updates.rows.values())
    boot, certificate = v.certificate(path.stem, plan, image, trust, methods, remotes,
                                      sends, typed, pairs=ids)
    expected, binding = pairs.obligations(source, path.stem, boot, image.code)
    files = {"Expected.lean": expected, "Certificate.lean": certificate, "Request.lean": binding,
             "creation.hex": boot.hex(), "runtime.hex": image.code.hex(), "abi.json": json.dumps(abi)}
    return files, ids, len(methods)


def main():
    path = Path(v.fixed.ROOT) / "examples/fixed/SharePool.lean"
    v.build_modules(*v.MIXED, *v.address_modules(path.read_text()), "IR.Auto.Batch.PairCertificate")
    files, ids, count = compile_methods(path, "native")
    assert count == 13 and ids == ([2], [4, 5])
    report = v.replay(files, "native")
    assert all(item["provider"] == "native_decide" for item in report["additional"])
    print(f"{path.stem} deployment and {count} methods checked, "
          f"{len(report['additional'])} native facts. Histories excluded.")


if __name__ == "__main__":
    main()
