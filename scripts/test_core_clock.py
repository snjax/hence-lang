"""A limit of the block time is part of the theorem, and the report says so for every package in it.

    python3 -B scripts/test_core_clock.py

The driver gives all packages of a certificate the same limits. The report does not rely on that: it reads
them from the theorem. Here two packages get different limits of the time, and one of them a smaller block. The
report has to state the lowest limit of the time and the largest block, and Lean has to confirm that no
history reaches a later block time.

The compiler uses the limit too: a product with the time needs no second word then. After the limit such code does
not do what its specification says, so it must not verify without the option.

The list of reasons to revert has the same limit. A result of `now + 3 * day` can be too large without it, and the
report has to say so. With it this reason is gone.
"""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "untrusted"), str(ROOT / "scripts")]
import core
from backend.core import stock
from core_suite import BEHAVIOR, DRIVER, FAST, accept, need, read_hex, reject

SMALL = ROOT / "tests/core/small"
LESS = core.BLOCK - 1000
RECORD = "def package : Package := "
MAIN, OTHER = 64, 48
# The theorem about two versions takes both limits as a premise of every step, so the lower one counts.
VERSIONS = f"""
example : ¬ verified.contract.Ticks (2^{OTHER}) := fun h => absurd (h.1 {OTHER} rfl) (by decide)
example : verified.contract.Ticks (2^{OTHER} - 1) :=
  ⟨fun n h => by cases (show some {OTHER} = some n from h); decide,fun n h => by cases (show some {MAIN} = some n from h); decide,
    fun n h => by cases (show none = some n from h)⟩
example {{me : World.Address}} {{j k : World.Execution.State}} (h : Between me (verified.contract.Keeps me) verified.contract.Ticks j k) :
    Sound.blockTime k < 2^{OTHER} := h.time.1 {OTHER} rfl
example (init : EVM.Bytes) (need : Nat) (h : Succession.Guarantee verified.contract init need) :
    verified.contract.base.whole.Pledge init need verified.contract.course .first
      (fun _ _ => True) verified.contract.Keeps verified.contract.Ticks := h.lives
"""
# A new transaction of a family finds a block time that every member allows.
FAMILY = f"""
example : ∃ x ∈ verified.guarantee.others, x.2.package = Other1.package := ⟨_,List.mem_cons_self,rfl⟩
example {{cs : List Child}} {{C : Child}} (mine : C ∈ cs) (same : C.package = Other1.package) {{w : Open.Chain}} {{k : World.Execution.State}}
    (h : Open.Opens cs w k) : Sound.blockTime k < 2^{OTHER} := (same ▸ h.ticks C mine) {OTHER} rfl
"""


def altered(text, second):
    """The text of a certificate in which the other package has the lower clock, and the main one a smaller block.
    The second version comes before the first one, and a contract after those that it creates."""
    head, *packages = text.split(RECORD)
    need(len(packages) == 2, "expected two packages")
    main, other = (0, 1) if second else (1, 0)
    for i, old, new in ((other, "clock := none", f"clock := some {OTHER}"), (main, "clock := none", f"clock := some {MAIN}"),
                        (main, f"block := {core.BLOCK}", f"block := {LESS}")):
        need(old in packages[i], f"no {old} in a package")
        packages[i] = packages[i].replace(old, new, 1)
    text = RECORD.join([head, *packages])
    end = "\nend Certificate\n"
    need(text.endswith(end), "the certificate ends in another way")
    return text.removesuffix(end) + (VERSIONS if second else FAMILY) + end


def check_digits(tmp):
    """A full-width clock can put a cutoff above 2^256. Check both digits and every copy."""
    source, folder = ROOT / "bench/studies/Epoch.hence", tmp / "Epoch"
    # Only the constructor should be lowered with the provisional layout.
    methods = []
    original = stock.Stock.method

    def record(self, m, kind):
        if kind == "method":
            methods.append((m["name"], self.limbs))
        return original(self, m, kind)

    with patch.object(stock.Stock, "method", record):
        stock.lower(json.loads(core.specification(source)))
    need(methods == [("active", {"cutoff"})], "a method saw a provisional layout")
    out = accept(DRIVER, "build", source, folder, *FAST)
    need(out["clock"] is None, "an unrequested clock assumption")
    digits = {(p["field"], p["length"]) for p in out["engraved"]["places"]}
    need(digits == {("cutoff.hi", 1), ("cutoff.lo", 32)}, "expected a carry and a full word in code")
    path = folder / "hints.json"
    original = path.read_text()
    for change in ("missing", "duplicate", "swapped"):
        hints = json.loads(original)
        fields = hints["places"]
        hi, lo = fields["cutoff.hi"], fields["cutoff.lo"]
        if change == "missing":
            del fields["cutoff.lo"]
        elif change == "duplicate":
            hi["part"] = "limbLow"
        else:
            hi["code"], lo["code"] = lo["code"], hi["code"]
        path.write_text(json.dumps(hints))
        reject(DRIVER, f"{change} cutoff digit", "verify", source, folder, *FAST,
               reasons={"condition"} if change == "swapped" else {"layout"})


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    core.tactics("compiled")
    clock = "--clock", 64
    with TemporaryDirectory(dir=ROOT / ".work", prefix="clock-") as tmp:
        tmp = Path(tmp)
        check_digits(tmp)
        old, new = SMALL / "Term.hence", SMALL / "TermV2.hence"
        said = accept(DRIVER, "build", old, tmp / "Term", *clock), accept(DRIVER, "build", new, tmp / "TermV2", *clock, "--callee", old, tmp / "Term")
        need([x["clock"] for x in said] == [64, 64], "the report does not state the limit of the time")
        wide = [{row["kind"] for m in accept(DRIVER, "build", SMALL / "Later.hence", tmp / f"Later{k}", *options)["methods"]
                 for row in m["reverts"]} for k, options in enumerate(((), clock))]
        need("result-width" in wide[0], "without a limit of the time the report does not say that the result can be too large")
        need("result-width" not in wide[1], "with a limit of the time the report still says that the result can be too large")
        # A packed time can be any ABI word, with or without a clock limit.
        # The overflow slot bounds the logical value even when the short form is in use.
        for k, options in enumerate(((), clock)):
            dst = tmp / f"Times{k}"
            report = accept(DRIVER, "build", ROOT / "bench/studies/Times.hence", dst, *options)
            parts = {p.get("part") for p in json.loads((dst / "hints.json").read_text())["places"].values()}
            need({"compact", "spill"} <= parts, "the time did not get an overflow slot")
            deadline = next(m for m in report["methods"] if m["signature"] == "deadline()")
            need(all(r["kind"] != "result-width" for r in deadline["reverts"]), "a packed time fits the ABI word")
        sizes = []
        for k, options in enumerate(((), clock)):
            accept(DRIVER, "build", SMALL / "Ramp.hence", tmp / f"Ramp{k}", *options)
            sizes.append(len(read_hex(tmp / f"Ramp{k}/runtime.hex")))
        # Three fields stand in both codes, with 33 bytes each.
        need(3*sizes[1] < 2*sizes[0], f"the code of Ramp has {sizes[1]} bytes with a limit of the time and {sizes[0]} without it")
        reject(DRIVER, "code for a limited time, for every time", "verify", SMALL / "Ramp.hence", tmp / "Ramp1", *FAST,
               reasons=BEHAVIOR, methods=["move()"])
        # The same packages without the limit.
        reject(DRIVER, "the first version for every time", "verify", old, tmp / "Term", *FAST, reasons={"condition"}, methods=["extend()"])
        reject(DRIVER, "the second version for every time", "verify", new, tmp / "TermV2", *FAST, "--callee", old, tmp / "Term",
               reasons={"condition", "callee"}, methods=["extend()"])
        for name, other in ("DeskV2", "Desk"), ("Maker", "Box"):
            accept(DRIVER, "build", SMALL / f"{other}.hence", tmp / other)
            accept(DRIVER, "build", SMALL / f"{name}.hence", tmp / name, "--callee", SMALL / f"{other}.hence", tmp / other)
            parts = [core.member(SMALL / f"{x}.hence", tmp / x) for x in (name, other)]
            write = core.certificate
            with patch.object(core, "certificate", lambda *args: altered(write(*args), parts[0].replaces)):
                found = core.check(parts[0], parts[1:], core.BLOCK, False)
            need((found["clock"], found["blockGasLimit"]) == (OTHER, core.BLOCK),
                 f"the report of {name} states clock {found['clock']} and block {found['blockGasLimit']}, but {other} has {OTHER} and {core.BLOCK}")
    print("clock: two versions and shorter code verify with it and not without it, two reports state the lowest limit, no history goes beyond it, "
          "and a sum with the block time can only be too large without it")


if __name__ == "__main__":
    main()
