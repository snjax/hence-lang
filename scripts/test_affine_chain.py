"""Synthesize simultaneous rounded fields and check the compact and pinned layouts."""
import argparse
import re
from pathlib import Path
from tempfile import TemporaryDirectory

from test_affine import compile_ast
from test_affine_ranges import measure
from test_auto import WORK, auto, checked_image, literal, sample, trial
from verify_auto import audit, parse_many


def variants(raw):
    order = b"    rebate = ?\n    fee = ?"
    divisor = str(2**128).encode()
    wide = re.sub(rb"\* (?:11|3)\b", b"* " + divisor, raw)
    more = raw.replace(b"rebate: UInt", b"rebate, reserve: UInt").replace(
        b"  external collect", b"""  invariant reserve * 5 <= rebate
  invariant rebate < (reserve + 1) * 5
  external view spare() = reserve
  external collect""").replace(order, b"    reserve = ?\n" + order)
    return {
        "Rebate": raw,
        "Wide": wide.replace(b"50000", str(2**256 - 1).encode()),
        "Reserve": more,
        "Reordered": more.replace(b"11", b"13").replace(order, b"    fee = ?\n    rebate = ?"),
        "Loose": raw.replace(b"fee < (rebate", b"fee <= (rebate"),
        "Cycle": raw.replace(b"11 <= gross", b"11 <= rebate").replace(
            b"gross < (fee", b"rebate < (fee"),
        "Missing": raw.replace(b"  invariant fee < (rebate + 1) * 3", b""),
    }


def cases(name):
    d = 13 if name == "Reordered" else 11
    limit, second = 50000, 3
    if name == "Wide":
        limit, d, second = 2**256 - 1, 2**128, 2**128
    gross = 0
    for amount in (0, d-1, 1, 2*d-1, 1, 12*d, limit-15*d, 1, 2**256-1):
        ok = gross+amount <= limit
        if ok:
            gross += amount
        fee = gross // d
        fields = dict(gross=gross, fee=fee, rebate=fee//second)
        if name in ("Reserve", "Reordered"):
            fields["reserve"] = fields["rebate"] // 5
        yield "collect", [amount], "success" if ok else "revert", None, fields
        for method, field in [("charge", "fee"), ("earned", "rebate"), ("spare", "reserve")]:
            if field in fields:
                yield method, [], "success", fields[field], fields


def main(linked, gas):
    sources = variants(sample("affine/Rebate"))
    models = dict(zip(sources, parse_many(*sources.values()), strict=True))
    for name in ("Loose", "Cycle", "Missing"):
        try:
            compile_ast(models[name])
        except ValueError as exc:
            assert "no independent" in str(exc), exc
        else:
            raise AssertionError(f"unexpected witness for {name}")
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        raw, model = sources["Wide"], models["Wide"]
        wide = compile_ast(model)
        divisor = ("lit", 2**128)
        assert wide.slots == {"gross": 0}
        assert wide.derived["rebate"] == ("div", ("div", ("scalar", "gross"), divisor), divisor)
        if linked or gas:
            package = base / "wide"
            package.mkdir()
            auto.prepare(package, raw, model)
            image = checked_image(package, model)
            if gas:
                measure("Wide", raw, model, image, literal(package, "creation.hex", 49152), cases)
            if linked:
                audit(package, raw, model, create=True)
        for name in ("Rebate", "Reserve", "Reordered"):
            raw, model = sources[name], models[name]
            compact = compile_ast(model)
            d = 13 if name == "Reordered" else 11
            expected = dict(fee=d, rebate=d*3)
            if name != "Rebate":
                expected["reserve"] = d*15
            assert compact.slots == {"gross": 0}
            assert compact.derived == {k: ("div", ("scalar", "gross"), ("lit", width))
                                       for k, width in expected.items()}
            full = compile_ast(model, compact=False)
            assert set(full.slots) == {"gross", *expected} and not full.derived
            assert len(compact.runtime) < len(full.runtime)
            if not (linked or gas):
                continue
            for layout, pins in (("compact", None), ("full", full.slots)):
                package = base / (name + layout)
                package.mkdir()
                auto.prepare(package, raw, model, pinned=pins)
                image = checked_image(package, model)
                assert image.runtime == (full if pins else compact).runtime
                if gas:
                    measure(name, raw, model, image, literal(package, "creation.hex", 49152), cases)
                if linked:
                    audit(package, raw, model, create=True)
        if linked:
            trial(base / "wrong", "Changed downstream rebate divisor", sources["Rebate"],
                  candidate=sources["Rebate"].replace(b"* 3", b"* 4"), reject=True)
    print("Checked dependent rounding, declaration order, pinned slots and incomplete bounds")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    parser.add_argument("--gas", action="store_true")
    args = parser.parse_args()
    main(args.linked, args.gas)
