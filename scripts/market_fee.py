"""Select the local Market price proof from four linked DSL views."""
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

import lake_build
import pool_workspace
import verify_market as market

ENGINE = "market-slices"
TEMPLATE = Path("examples/historical/Exchange.hence")


def operands(files):
    """Ask Lean to expand local transitions and compare both quote directions."""
    module = "Hence.DSL.Exchange.Fee"
    lake_build.build(module, stdout=subprocess.DEVNULL)
    query = f"import {module}\nopen Hence\nset_option maxRecDepth 160000\n"
    query += market.literal("shares", "List Nat", files["LiquidityToken.hence"])
    query += market.literal("base", "List Nat", files["Exchange.hence"])
    query += """
#eval show IO Unit from do
  match DSL.SwapFee.read shares base with
  | .ok (net,scale) => IO.println s!"FEE {net} {scale} {swapNet} {swapScale}"
  | .error reason => throw (IO.userError reason)
"""
    result = lake_build.run(market.ROOT, "env", "lean", "--stdin", text=True,
                            input=query, capture_output=True)
    if result.returncode:
        raise ValueError((result.stdout + result.stderr).strip())
    line, = [s for s in result.stdout.splitlines() if s.startswith("FEE ")]
    net, scale, base_net, base_scale = map(int, line.split()[1:])
    for n, d in ((net, scale), (base_net, base_scale)):
        if not 256 <= n < d <= 65535:
            raise ValueError("Invalid price operands")
    return (net, scale), (base_net, base_scale)


def configure(root, wanted, local):
    """Edit only the compiler's template, never the selected DSL or Lean code."""
    path = root / TEMPLATE
    original = path.read_bytes()
    net, scale = (str(n).encode() for n in local)
    replace = dict(zip((net, scale), (str(n).encode() for n in wanted), strict=True))
    numbers = re.compile(rb"\b[0-9]+\b")
    counts = Counter(k for k in numbers.findall(original) if k in replace)
    if counts != {net: 3, scale: 2}:
        raise ValueError("Unexpected local Exchange fee template")
    path.write_bytes(numbers.sub(lambda m: replace.get(m[0], m[0]), original))
    return hashlib.sha256(original).hexdigest()


def dispatch(source, folder=None, create=False, *, engine=ENGINE, history=None, trace=None, compare=False,
             requests=None, cover=False):
    if engine not in ("market", ENGINE):
        raise ValueError("Expected a Market fee profile")
    model = engine == "market"
    import protocol_package as package
    files = market.read(source, market.SOURCES)
    wanted, local = operands(files)
    fee = dict(net=wanted[0], scale=wanted[1])
    if wanted == local:
        if folder is None:
            print(f"Swap fee  1 - {wanted[0]}/{wanted[1]}")
            return package.explain(engine, files)
        report = package.replay_reference(engine, source, folder, create, model=model, history=history,
                                          trace=trace, compare=compare, requests=requests, cover=cover)
        report["swapFee"] = fee
        return report
    if os.environ.get("HENCE_MARKET_SPECIALIZED"):
        raise ValueError("Rebuilt price model disagrees with the selected fee")

    with pool_workspace.isolated(engine, folder, lambda root: configure(root, wanted, local)) as (root, run):
        args = ["--engine", engine]
        if folder is None:
            command = "explain"
            if model:
                args += ["--trust", "native"]
        else:
            if model:
                # Rebuild both reference images from the local fee template.
                # The independently constructed goal still names the user
                # sources and literal images. No package code enters Lake.
                run("backend/exchange.py")
                run("backend/market.py")
            command = "build" if create else "verify"
            args = [folder.absolute(), *args, "--trust", "native"]
            if history is not None:
                path = root / "history.json"
                path.write_bytes(history)
                args.extend(["--history", path])
            if trace is not None:
                args.extend(["--replay", trace.absolute()])
            if requests is not None:
                args.extend(["--requests", requests.absolute()])
            if compare:
                args.append("--compare")
            if cover:
                args.append("--cover")
        output = run("scripts/hence.py", command, source.absolute(), *args,
                     extra_env={"HENCE_MARKET_SPECIALIZED": "1"})
        if folder is None:
            details = output[output.index("Swap fee  "):]
            print(details, end="")
            return
        report = json.loads(output.splitlines()[-1])
        scope = "Market.ModelDelivery" if model else "market-linked-slices"
        if report["swapFee"] != fee or report["scope"] != scope or report["trust"]["policy"] != "native":
            raise ValueError("Unexpected specialized verifier result")
        if cover:
            package.require_coverage(report.get("coverage"))
        return report
