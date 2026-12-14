"""Pin Quota images and creation programs independently of the assembler."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parents[1] / "FormalEVM" / "Upgrade"
PROFILES = {
    "quota": "Upgrade",
    "quota2": "Upgrade.Second",
    "quota3": "Upgrade.Third",
    "proxy": "Upgrade.Proxy",
}
ROOTS = [
    "Upgrade.binding", "Upgrade.dispatch_iff", "Upgrade.unique", "Upgrade.complete",
    "Upgrade.Creation.deployment", "Upgrade.Creation.initializes", "Upgrade.malformed",
    "Upgrade.upgradeSuccess", "Upgrade.migrateStorage", "Upgrade.methods",
    "Upgrade.Installed.step", "Upgrade.History.installed",
    "Upgrade.Second.dispatch_iff", "Upgrade.Second.inactive", "Upgrade.Second.methods",
    "Upgrade.Proxy.sampleRuntime", "Upgrade.Proxy.sampleCreation", "Upgrade.Proxy.Addresses.link",
    "Upgrade.Proxy.prepare", "Upgrade.Proxy.dispatch", "Upgrade.Proxy.refusal",
    "Upgrade.Proxy.Ready.selected", "Upgrade.Proxy.Ready.matches", "Upgrade.Proxy.Ready.bounded",
    "Upgrade.Proxy.acceptResult", "Upgrade.Proxy.rejectResult", "Upgrade.Proxy.run",
    "Upgrade.Proxy.secondDeployment", "Upgrade.Proxy.proxyDeployment", "Upgrade.Proxy.launched",
    "Upgrade.rights", "Upgrade.afterUpgrade", "Upgrade.profile", "Upgrade.available",
    "Upgrade.Proxy.success", "Upgrade.Proxy.Ready.rollback", "Upgrade.Proxy.Ready.available",
    "Upgrade.Proxy.Ready.applied", "Upgrade.Proxy.Ready.unchanged", "Upgrade.Proxy.History.live",
    "Upgrade.Proxy.Ready.migrated", "Upgrade.Proxy.After.held", "Upgrade.Proxy.After.rights",
    "Upgrade.Third.binding", "Upgrade.Third.interfaces", "Upgrade.Third.unique",
    "Upgrade.Third.dispatch_iff", "Upgrade.Third.malformed", "Upgrade.Third.profile",
    "Upgrade.Third.entitlement", "Upgrade.Third.migratedInvariant", "Upgrade.Third.canSpend",
    "Upgrade.Third.spendRemap", "Upgrade.Third.consumeV3", "Upgrade.Third.readV3",
    "Upgrade.Third.reportV3", "Upgrade.Third.rebaseV3", "Upgrade.Third.rebaseProfile",
    "Upgrade.Third.reportProfile", "Upgrade.Third.legacyProfile",
    "Upgrade.Proxy.runCode", "Upgrade.Proxy.availableCode", "Upgrade.Proxy.launchedCode",
    "Upgrade.Third.deployment", "Upgrade.Third.launched", "Upgrade.Third.History.live",
    "Upgrade.Third.Ready.selected", "Upgrade.Third.Ready.run", "Upgrade.Third.Ready.available",
    "Upgrade.Third.Ready.applied", "Upgrade.Third.Ready.rollback", "Upgrade.Third.Ready.unchanged",
    "Upgrade.Third.ReportRep.agree", "Upgrade.Third.Ready.migrated", "Upgrade.Third.Ready.progress",
    "Upgrade.Third.After.held", "Upgrade.Third.After.rights", "Upgrade.Third.After.reports",
    "Upgrade.Third.gasParity", "Upgrade.Proxy.isolated", "Upgrade.Third.audit",
    "Upgrade.Third.Audit.atCall", "Upgrade.Third.Audit.replayed", "Upgrade.Third.Accounted.series",
    "Upgrade.Third.Accounted.storage", "Upgrade.Third.Accounted.reports", "Upgrade.Third.Accounted.rights",
    "Upgrade.Template.destinations", "Upgrade.Template.declared", "Upgrade.Template.locations",
    "Upgrade.Template.migrated", "Upgrade.Template.installs", "Upgrade.Template.launched",
    "Upgrade.Template.ready", "Upgrade.Template.continued", "Upgrade.Template.processed",
    "Upgrade.Template.available", "Upgrade.Template.certified",
]


def check():
    subprocess.run([sys.executable, HERE / "build.py", "--check"], check=True)


def audit() -> str:
    lines = []
    for artifact, namespace in PROFILES.items():
        for kind, name in [("runtime", "code"), ("init", "init")]:
            data = bytes.fromhex((HERE / f"{artifact}.{kind}.hex").read_text())
            lines.append(f"example : {namespace}.{name} = {list(data)} := by decide +kernel")
    return "\n".join(lines)


def linked(first: int, second: int, data: bytes) -> str:
    """Render an independent Lean equality for a concrete deployment pair."""
    if not (10 < first < 2**160 and 10 < second < 2**160 and first != second):
        raise ValueError("Expected distinct non-precompile implementation addresses")
    if len(data) != 93:
        raise ValueError("Expected 93 bytes of Quota proxy creation code")
    return f"""import FormalEVM.Upgrade.Proxy.Migration
open FormalEVM.Upgrade.Proxy
def targets : Addresses := ⟨{first}, {second}⟩
example : targets.creation = {list(data)} := by decide +kernel
example : targets.runtime = {list(data[25:])} := by decide +kernel
"""


def main():
    import argparse
    from tempfile import TemporaryDirectory

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--link", nargs=2, type=lambda a: int(a, 0), required=True,
                        metavar=("V1", "V2"), help="Bind deployed Quota implementation addresses")
    parser.add_argument("--image", type=Path, help="Check existing hexadecimal proxy initcode")
    args = parser.parse_args()
    first, second = args.link
    if args.image:
        data = bytes.fromhex(args.image.read_text().strip().removeprefix("0x"))
    else:
        data = bytes.fromhex(subprocess.check_output(
            [sys.executable, HERE / "build.py", "--link", str(first), str(second)], text=True
        ))
    source = linked(first, second, data)
    root = HERE.parents[1]
    subprocess.run(["lake", "build", "FormalEVM.Upgrade.Proxy.Migration"],
                   check=True, cwd=root, stdout=sys.stderr)
    with TemporaryDirectory(dir=root / ".lake") as scratch:
        path = Path(scratch) / "LinkedQuota.lean"
        path.write_text(source)
        subprocess.run(["lake", "env", "lean", path], check=True, cwd=root, stdout=sys.stderr)
    print(data.hex())


if __name__ == "__main__":
    main()
