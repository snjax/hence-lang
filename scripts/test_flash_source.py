"""Check the full Flash source as data, including mutations bypassing preflight."""
from pathlib import Path
from tempfile import TemporaryDirectory

import land_flash as flash

SOURCE = flash.ROOT / "examples/flash/FullFlash.hence"


def kernel(raw, changes):
    # All variable inputs in the test statements are arrays of natural numbers.
    lines = [f"""import Hence.DSL.FlashSource
import Hence.Flash.ClientSpec

open Hence.DSL
set_option maxRecDepth 28000
set_option maxHeartbeats 8000000

def target : FlashSource.Project :=
  ⟨⟨{flash.SENDER},0,5005,4000,7,[0,4001,3000,1999,1998,1,2]⟩,
    Examples.Flash,Examples.FlashClient,[⟨"repay","flash"⟩]⟩

example : FlashSource.Translation {list(raw)} [256,30,20] target.plan
    Examples.Flash Examples.FlashClient := ⟨by decide +kernel⟩
"""]
    for changed in changes:
        lines.append(f"""example : (FlashSource.parse {list(changed)} [256,30,20]).toOption ≠ some target := by
  decide +kernel
""")
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Source.lean"
        path.write_text("\n".join(lines))
        flash.fixed.run(flash.ROOT, "env", "lean", "--trust=0", str(path))


def main():
    raw = SOURCE.read_bytes()
    changes = [
        raw.replace(b"lender, amount)", b"lender, fees)"),
        raw.replace(b"callback flash.repay", b"external repay"),
        raw.replace(b"1000", b"1001"),
        raw.replace(b"repay(premium)", b"repay(amount)"),
        raw.replace(b"during flash", b"during flash views allowed"),
        raw.replace(b"flash.repay", b"other.repay"),
        raw.replace(b"lender, amount)", b"msg.sender, amount)"),
        raw.replace(b"require received >= cash + fee else Underpaid(received, cash + fee)", b""),
        raw.replace(b"flash.repay", b"other.repay").replace(b"during flash", b"during other"),
        raw.replace(b"msg.sender == lender", b"msg.sender != lender"),
        raw.replace(b"nonce = 0", b"nonce = 2"),
        raw.replace(b"asset.transfer(borrower", b"asset.transfer(lender"),
        raw + b"\n#eval 30 + 1\n",
        raw + b"\nexample : True := trivial\n",
        raw.replace(b"borrower = 7", b"borrower = 7 borrower = 8"),
        raw + bytes([128]),
    ]
    if raw in changes:
        raise ValueError("Flash source mutation had no effect")
    edited = raw.replace(b"5005", b"5004").replace(b"\n", b"\r\n")
    good, changed, *bad = flash.source_plans([raw, edited, *changes])
    if (good != "ok 5005 4000 7 0 4001 3000 1999 1998 1 2" or
            changed != good.replace("5005", "5004") or any(not s.startswith("error ") for s in bad)):
        raise ValueError(f"Unexpected preflight result: {good}, {changed}, {bad}")
    # source_plans builds the parser only. This test also imports the bytecode proof.
    flash.fixed.run(flash.ROOT, "build", "Hence.Flash.Tail")
    flash.fixed.run(flash.ROOT, "env", "lean", "tests/FlashSource.lean")
    kernel(raw, changes[:4] + [edited])
    print("The kernel distinguished the read policy, callback, both methods and scenario changes.")
    p = flash.Profile()
    case, none = flash.request(SOURCE.with_name("allowance.json"))
    files = flash.artifacts(p, case, raw)
    legacy = flash.artifacts(p, case, none)
    if (set(files) != set(legacy) | {"project.hence"} or files["project.hence"].encode() != raw or
            any(files[k] != v for k, v in legacy.items() if k != "LandedFlash.lean")):
        raise ValueError("Full declaration changed the bytecode or the forecast")
    if "PolicySpec Flash.code DSL.Examples.Flash.windows" not in legacy["LandedFlash.lean"]:
        raise ValueError("JSON profile omitted callback policy")
    if "WriteSet.Confined Flash.code [0]" not in legacy["LandedFlash.lean"]:
        raise ValueError("JSON profile omitted the lender storage frame")
    theorem = files["LandedFlash.lean"]
    if (f"DSL.FlashSource.Translation {list(raw)}" not in theorem or
            'DSL.Examples.Flash.windows = [⟨"repay","flash"⟩] ∧' not in theorem or
            "entry : PolicySpec runtime DSL.Examples.Flash.windows" not in theorem or
            "suffix : TailIndependent runtime" not in theorem or
            "loanFrame : WriteSet.Confined runtime [0]" not in theorem or
            any(f"{name}Frame :" not in theorem for name in ("loan", "fees", "repay")) or
            "WindowSpec Flash.code Client.code ∧" not in theorem):
        raise ValueError("Missing proof obligations in delivery")
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for name, text in files.items():
            (folder / name).write_text(text)
        flash.verify_outputs(folder, files)
        for key in files:
            path = folder / key
            path.write_bytes(path.read_bytes() + b" ")
            try:
                flash.verify_outputs(folder, files)
            except ValueError:
                pass
            else:
                raise ValueError("Accepted altered " + key)
            path.write_text(files[key])
    print("Flash ABI, preflight, matching JSON images and nine artifact substitutions checked.")


if __name__ == "__main__":
    main()
