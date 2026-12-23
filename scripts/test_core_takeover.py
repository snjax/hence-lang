"""What the next version no longer accepts, and what its calls cost behind the code of the first one.

    python3 -B scripts/test_core_takeover.py

An upgrade can take away a method, receive(), the payment for a method or the right to call it as a view.
Users of the contract have to learn all of this from the report. A call of the second version also needs
more gas than its own bound says, and every call has to fit a transaction, a plain payment included.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "untrusted")]
from core_suite import DRIVER, FAST, accept, need, reject

SMALL = ROOT / "tests/core/small"
SAYS = {"PurseV2": (["put()", "receive()"], ["give(uint256) takes no ether any more", "half() is not a view any more"]),
        "PurseV3": (["put()", "give(uint256)", "half()"], [])}


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="takeover-") as tmp:
        tmp = Path(tmp)
        first = SMALL / "Purse.hence", tmp / "Purse"
        accept(DRIVER, "build", *first)
        for name, expected in SAYS.items():
            said = accept(DRIVER, "build", SMALL / f"{name}.hence", tmp / name, "--callee", *first)
            up = said["upgrade"]
            need((up["removed"], up["narrowed"]) == expected, f"the report of {name} says {up['removed']} and {up['narrowed']}, expected {expected}")
            own, behind = ({row["signature"]: row["gas"] for row in rows} for rows in (said["methods"], up["calls"]))
            need(own.keys() == behind.keys() and all(own[m] < behind[m] for m in own), f"{name}: {behind} does not exceed {own} everywhere")
        # Here receive() costs the most. The version alone fits this limit, but behind the first one it does not.
        most = max(behind, key=behind.get)
        need(most == "receive()" and own[most] + 53_000 > said["upgrade"]["gas"], "a plain payment should cost more than the upgrade and all methods")
        case = "verify", SMALL / "PurseV3.hence", tmp / "PurseV3", "--callee", *first, *FAST, "--block-gas-limit"
        reject(DRIVER, "a limit below a payment after the upgrade", *case, 21_000 + behind[most] - 1, reasons={"gas"}, goal="after it fit a transaction",
               methods=["setCode(address)"])
        accept(DRIVER, *case, 21_000 + behind[most])
    print("takeover: two reports list what the new version refuses, and a plain payment has to fit the limit")


if __name__ == "__main__":
    main()
