"""Pin Quota images and creation programs independently of the assembler."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parents[1] / "FormalEVM" / "Upgrade"
PROFILES = {"quota": "Upgrade", "quota2": "Upgrade.Second", "proxy": "Upgrade.Proxy"}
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
