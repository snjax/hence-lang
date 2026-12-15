"""Storage words, Nat intermediates and static writes across the scalar pipeline."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, auto, checked_image, literal, parse, sample, trial
from test_auto_branches import ops
from test_auto_word import bypass_static
from verify_auto import audit
from backend.auto_word import MAX, storage_bounds


def flip_comparison(image):
    # Preserve the router, constructor and stack shape.
    position, = [pc for pc, op in ops(image.runtime, image.starts[1]) if op in (0x10, 0x11)]
    code = bytearray(image.runtime)
    code[position] ^= 1
    image.runtime = bytes(code)


def check(base, name, raw, linked):
    data = parse(raw)
    path = base / name
    path.mkdir()
    auto.prepare(path, raw, data)
    image = checked_image(path, data)
    init = literal(path, "creation.hex", 49152)
    print(name, len(init), "creation bytes,", len(image.runtime), "runtime bytes", flush=True)
    if linked:
        audit(path, raw, data, create=True)
    return image, init


def main(linked):
    WORK.mkdir(exist_ok=True)
    # The absence of a known lowering cannot authorize dropping a guard.
    x, y, z = ("arg", 0), ("arg", 1), ("arg", 2)
    for t in [("div", ("mul", x, y), z), ("div", ("add", x, y), z),
              ("div", ("add", ("add", x, y), z), ("lit", 2))]:
        assert list(storage_bounds(t, [])) == [("le", t, ("lit", MAX))]
    assert not list(storage_bounds(("add", ("sub", x, y), y), []))
    assert not list(storage_bounds(("add", y, ("sub", x, y)), []))
    raw = sample("Count")
    explicit = raw.replace(b"uint256", b"Nat").replace(
        b"total += n", b"total += n let room = 2^256 - 1 - (total + n)")
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        image, init = check(base, "Count", raw, linked)
        code = image.runtime
        body = [op for _, op in ops(code, image.starts[1])]
        assert len(code) <= 62 and len(init) <= 75
        assert body.count(0x35) == 1 and 0x19 in body and 0x7f not in body
        alt, alt_init = check(base, "Explicit", explicit, False)
        assert (init, code) == (alt_init, alt.runtime)
        if linked:
            trial(base / "static", "Overflow without static exception", raw,
                  fault=bypass_static, reject=True, reason="unsolved goals")
            trial(base / "reverse", "Incorrect overflow comparison", raw,
                  fault=flip_comparison, reject=True)
        for name, effect in [
            ("Refund", b"total += n total -= n"),
            ("Guarded", b"if n < 8 { total += n }"),
            ("Average", b"total = (total + n) / 2"),
            ("Scale", b"total = n * 3"),
            ("Rate", b"total = n * 3 / 5"),
        ]:
            candidate, _ = check(base, name, raw.replace(b"total += n", effect), linked)
            if name in ("Rate", "Average", "Refund"):
                assert len(candidate.runtime) <= {"Rate": 66, "Average": 72, "Refund": 59}[name]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="replay certificates and corruptions")
    main(parser.parse_args().linked)
