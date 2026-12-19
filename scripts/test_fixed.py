"""Fast template checks and an optional kernel test against a built FixedToken package."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import fixed_supply as fixed
import verify_fixed

SAMPLE = (fixed.ROOT / "examples/tokens/StableB.hence").read_bytes().decode("utf-8")


def fast():
    p = fixed.parse(SAMPLE)
    assert p == fixed.Parameters("StableB", "Stable B", "STB", 6, 10**24)
    init, code = fixed.compile_images(p)
    assert len(code) == 709 and len(init) == 806 and init.endswith(code)
    original = fixed.Parameters("Original", "Formal Token", "FMT", 18, 10**24)
    a, b = fixed.compile_images(original)
    assert (a, b) == tuple(fixed.hexcode(fixed.ROOT / "backend", "token." + kind)
                          for kind in ("creation", "runtime"))
    assert code != b and init[:-len(code)] == a[:-len(b)]
    for old, new in [("Stable B", "e"), ("STB", "Z"), ("= 6", "= 0"),
                     ("= 6", "= 255"), ("10^24", "1"), ("10^24", str(2**80 - 1))]:
        init2, code2 = fixed.compile_images(fixed.parse(SAMPLE.replace(old, new)))
        assert code2 != code and len(code2) == len(code)
        assert init2.endswith(code2) and len(init2) == len(init)
        assert (init2[:-len(code2)] == init[:-len(code)]) == (old != "10^24")
    for old, new in [("StableB", "Token"), ("Stable B", ""), ("Stable B", "longlonglongq"),
                     ("STB", "abcd"), ("STB", "!"), ("10^24", "0"), ("10^24", str(2**80)),
                     ("= 6", "= -1"), ("= 6", "= 256"), ("= 6", "= 1 decimals = 2"),
                     ("10^24", "10^25"), ("10^24", "10+1"), ("}", "} extra")]:
        try:
            fixed.parse(SAMPLE.replace(old, new))
        except ValueError:
            pass
        else:
            raise AssertionError((old, new))
    with TemporaryDirectory() as folder:
        for old, new in [("10^24", "1"), ("= 6", "= 18")]:
            try:
                fixed.library(Path(folder), SAMPLE.replace(old, new), stable=True)
            except ValueError:
                pass
            else:
                raise AssertionError("Stable profile accepted incompatible units")
    print("Verified original images, fixed-width limits and profile restrictions")


def rejected_lean(text, *messages):
    with TemporaryDirectory(dir=fixed.ROOT) as root:
        path = Path(root) / "Request.lean"
        path.write_text(text)
        proc = subprocess.run(["lake", "env", "lean", "--trust=0", path],
                              cwd=fixed.ROOT, text=True, capture_output=True)
        output = proc.stdout + proc.stderr
        assert proc.returncode != 0 and all(m in output for m in messages), output
        return output


def sources():
    """Test the ordinary declaration, byte fidelity and the two inert input paths."""
    example = fixed.ROOT / "examples/tokens/OpenToken.hence"
    full = example.read_bytes().decode("ascii")
    p = fixed.parse(full)
    assert p == fixed.Parameters("OpenToken", "Open Token", "OPN", 18, 10**24)
    bad_body = full.replace("move(owner, to, value)", "move(to, owner, value)")
    try:
        fixed.parse(bad_body)
    except ValueError as error:
        assert "unsupported implementation of transferFrom" in str(error), error
    else:
        raise AssertionError("Wrong transfer accepted")
    # Even when the producer skips the previous check and proposes the
    # original model, the kernel must reject the changed body at Translation.
    rejected_lean(fixed.declaration(bad_body, p), "TokenSource.parse sourceBytes", "is false")
    # Check that both ordinary and abbreviated programs go into Expected as
    # inert data even if an extra command follows the final declaration.
    for source in (full, SAMPLE):
        token = fixed.parse(source)
        contents = source.replace("\n", "\r\n")
        raw = str(list(contents.encode("ascii")))
        assert raw in fixed.declaration(contents, token)
        assert raw in verify_fixed.expected(contents, token.contract)
        marker = "UNEXPECTED_TOKEN_CODE"
        command = f'#eval IO.println "{marker}"'
        changed = source + "\n" + command + "\n"
        try:
            fixed.parse(changed)
        except ValueError:
            pass
        else:
            raise AssertionError("Trailing command accepted")
        text = verify_fixed.expected(changed, token.contract)
        assert marker not in text and marker not in fixed.declaration(changed, token)
        output = rejected_lean(text, "unexpected character in token contract")
        assert marker not in output, output
    print("Verified full declaration, rejected changed transfer and extra Lean commands")


def negative(folder):
    """Rebuild only the proof imports. Each rejected file must fail at the binding theorem."""
    subprocess.run(["lake", "build", "FixedStableB.Bridge"], check=True, cwd=folder)
    with TemporaryDirectory(dir=folder) as tmp:
        temp = Path(tmp)
        for case in ["control", "creation", "runtime", "supply", "decimals", "spelling"]:
            for kind in ["creation", "runtime"]:
                b = bytearray(fixed.hexcode(folder, kind))
                if kind == case:
                    b[0] ^= 1
                (temp / (kind + ".hex")).write_text("0x" + b.hex())
            source = SAMPLE
            if case == "supply":
                source = SAMPLE.replace("10^24", "10^23")
            if case == "decimals":
                source = SAMPLE.replace("= 6", "= 7")
            if case == "spelling":
                source += "\n"
            text = ("import FixedStableB.Bridge\n" + verify_fixed.expected(source, "StableB")
                    + verify_fixed.binding("StableB", fixed.hexcode(temp, "creation"),
                                           fixed.hexcode(temp, "runtime")))
            path = temp / "Binding.lean"
            path.write_text(text)
            proc = subprocess.run(["lake", "env", "lean", "--trust=0", str(path)],
                                  text=True, capture_output=True, cwd=folder)
            if case == "control":
                assert proc.returncode == 0, proc.stdout + proc.stderr
            elif case in ("supply", "decimals", "spelling"):
                assert (proc.returncode != 0 and "is false" in proc.stdout
                        and "StableB.sourceBytes" in proc.stdout), proc.stdout + proc.stderr
            else:
                assert (proc.returncode != 0 and "type mismatch" in proc.stdout.lower()
                        and "StableB.conforms" in proc.stdout), proc.stdout + proc.stderr
        abi = json.loads((folder / "abi.json").read_text())
        event = next(i for i in abi if i["type"] == "event")
        event["inputs"][0]["indexed"] = 1
        (temp / "abi.json").write_text(json.dumps(abi))
        proc = subprocess.run(["python3", fixed.ROOT / "scripts/verify_fixed.py",
                               fixed.ROOT / "examples/tokens/StableB.hence", temp],
                              text=True, capture_output=True)
        assert proc.returncode != 0 and "ABI differs" in proc.stderr, proc.stdout + proc.stderr
    print("Verified binding and rejected mutated creation, runtime, supply, decimals, source spelling and ABI")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative", type=Path, help="path to the StableB package")
    parser.add_argument("--sources", action="store_true", help="exercise the parsed full token example")
    args = parser.parse_args()
    fast()
    if args.sources:
        sources()
    if args.negative:
        negative(args.negative.resolve())
