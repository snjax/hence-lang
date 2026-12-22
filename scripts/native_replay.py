"""Optional local Lean evaluator for native network histories on Linux."""
import os
import subprocess
import sys

import lake_build


# Dependency order matters for the module initializers. Only local library
# targets belong here. A request, source or delivery never supplies a path.
MODULES = (
    "World.Layout", "World.Frame", "DSL.Boundary", "EVM.Bytes", "DSL.Core",
    "EVM.Machine", "EVM.Keccak", "World.Dependency", "EVM.Replay", "World.Pure",
    "EVM.Path", "World.Calls", "EVM.Storage", "World.CallProof", "World.Execution",
)


def plugins(inventory, audit):
    if (getattr(audit, "policy", None) != "native" or sys.platform != "linux"
            or not inventory or not inventory.startswith(("market-replay", "three-history",
                                                          "market-factory-requests", "market-factory-history"))
            or lake_build.using_prebuilt_imports() or os.getenv("HENCE_NATIVE_REPLAY") == "0"):
        return ()
    # Lake validates the target against its imports and toolchain. A missing
    # C toolchain only disables acceleration. Lean errors still fail replay.
    try:
        lake_build.build("+Hence.World.Execution:dynlib", stdout=subprocess.DEVNULL,
                         stderr=subprocess.DEVNULL)
    except subprocess.CalledProcessError:
        return ()
    lib = lake_build.ROOT / ".lake/build/lib/lean"
    paths = [lib / ("hence_Hence_" + name.replace(".", "_") + ".so") for name in MODULES]
    if not all(path.is_file() and not path.is_symlink() for path in paths):
        return ()
    return tuple(f"--plugin={path}" for path in paths)
