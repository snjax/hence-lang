"""Choose a shared rejection branch from receipt gas and certify its literal bytes."""
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_tune
from test_auto import WORK, parse, trial
from test_auto_uniform import ODD, SCALE
from test_auto_workload import score
from verify_auto import audit, checked_image, obj


def profile(raw, args, outputs):
    parsed = parse(raw)
    calls = [dict(name="empty", input="0x", expect="revert", output="0x")]
    for j, (tag, expected) in enumerate(zip(parsed["selectors"], outputs, strict=True)):
        data = f"0x{tag:08x}" + "".join(f"{x:064x}" for x in args)
        output = f"0x{expected:064x}"
        calls += [
            dict(name=f"ok{j}", input=data, expect="success", output=output),
            dict(name=f"tail{j}", input=data+"ff", expect="success", output=output),
            dict(name=f"paid{j}", input=data, value=1, expect="revert", output="0x"),
            dict(name=f"short{j}", input=data[:-2], expect="revert", output="0x"),
        ]
    seen = None
    for rejections in (False, True):
        # Keep the exact same transactions. Only the cost function changes.
        for call in calls:
            call["weight"] = 16 if (call["expect"] == "revert") == rejections else 1
        workload = obj(dict(version=1, calls=calls))
        with TemporaryDirectory(dir=WORK) as tmp:
            path, report = auto_tune.select(Path(tmp), raw, parsed, workload)
            best = score(report)
            base, gate = (report["candidates"][k] for k in ("default", "precheck"))
            assert gate["deploy"] > base["deploy"]
            assert gate["gas"]["empty"] == 21031
            assert all((gate["gas"][c["name"]] < base["gas"][c["name"]]) ==
                       (c["expect"] == "revert") for c in calls)
            assert (report["winner"] == "precheck") == rejections
            assert seen is None or seen == report["observed"]
            seen = report["observed"]
            assert checked_image(path, parsed).precheck == rejections
            print(f"arity {len(args)}, {report['winner']}: {base['total']} -> {best['total']}", flush=True)
            if rejections:
                audit(path, raw, parsed, create=True)


def shrink(image):
    assert image.precheck and image.runtime[1] == 36
    image.runtime = image.runtime[:1] + bytes([35]) + image.runtime[2:]


def main():
    WORK.mkdir(exist_ok=True)
    profile(ODD, [511], [511, 255])
    profile(SCALE, [0, 777], [3, 70])
    with TemporaryDirectory(dir=WORK) as tmp:
        trial(Path(tmp)/"short", "Corrupted early rejection threshold", ODD,
              router="precheck", fault=shrink, reject=True, reason="decide")


if __name__ == "__main__":
    main()
