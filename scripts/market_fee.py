"""Specialize Market proofs from the linked quote views and observed payment guards."""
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


def operands(files, *, model=False):
    """Ask Lean to expand local transitions and compare both quote directions."""
    modules = ["Hence.DSL.Exchange.Fee"]
    if model:
        modules.extend(["Hence.DSL.Exchange.Sources", "Hence.DSL.Exchange.Trade.Spec"])
    lake_build.build(*modules, stdout=subprocess.DEVNULL)
    query = "".join(f"import {module}\n" for module in modules)
    query += "open Hence\nset_option maxRecDepth 160000\n"
    if model:
        query += market.source_literals(files)
        query += """
open DSL.Exchange.Full.Liquidity.Term in
#eval show IO Unit from do
  let deps := DSL.Exchange.Full.dependencies shares base
  let .ok p := DSL.Service.parse actions deps | throw (IO.userError "Invalid Exchange actions")
  let some x := Floor.select? p | throw (IO.userError "Different Exchange model: missing seed guard")
  let some strict := DSL.Exchange.Full.Trade.payoutStrict? p |
    throw (IO.userError "Different Exchange model: missing payout guard")
  IO.println s!"PAYOUT {strict.toNat} {DSL.Exchange.Full.Trade.payoutStrict.toNat}"
  for side in [DSL.Exchange.Exact.input, .output] do
    let some mode := DSL.Exchange.Full.Trade.saleStrict? p side |
      throw (IO.userError "Different Exchange model: expected a shared token sale bound")
    IO.println s!"SALE {mode.toNat} {(DSL.Exchange.Full.Trade.saleStrict side).toNat}"
  IO.println s!"FLOOR {x.strict.toNat} {x.amount} {defaultFloor.strict.toNat} {defaultFloor.amount}"
"""
    else:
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
    if not model:
        return (net, scale), (base_net, base_scale)
    line, = [s for s in result.stdout.splitlines() if s.startswith("FLOOR ")]
    strict, amount, base_strict, base_amount = map(int, line.split()[1:])
    for op, n in ((strict, amount), (base_strict, base_amount)):
        if op not in (0, 1) or not 0 <= n < (1 << 32) - op:
            raise ValueError("Different Exchange model: effective initial payment exceeds PUSH4")
    line, = [s for s in result.stdout.splitlines() if s.startswith("PAYOUT ")]
    payout, base_payout = map(int, line.split()[1:])
    low, high = [tuple(map(int, s.split()[1:])) for s in result.stdout.splitlines() if s.startswith("SALE ")]
    return ((net, scale, strict, amount, payout, low[0], high[0]),
            (base_net, base_scale, base_strict, base_amount, base_payout, low[1], high[1]))


def guard(strict, amount):
    return f"msg.value {'>' if strict else '>='} {amount}".encode()


def payout_guard(strict):
    return b"require tokens > minTokens" if strict else b"require tokens >= minTokens"


def sale_minimum(strict):
    return (b"require eth > minEth" if strict else b"require eth >= minEth") + b"\n    send"


def sale_maximum(strict):
    return (b"require sold < maxTokens" if strict else b"require sold <= maxTokens") + b"\n    send"


def configure(root, wanted, local):
    """Edit only the compiler's template, never the selected DSL or Lean code."""
    path = root / TEMPLATE
    original = path.read_bytes()
    if local[2:] != wanted[2:]:
        actions = path.with_name("ExchangeActions.hence")
        source = actions.read_bytes()
        for render, selection in ((guard, slice(2, 4)), (payout_guard, slice(4, 5)),
                                  (sale_minimum, slice(5, 6)), (sale_maximum, slice(6, 7))):
            if local[selection] == wanted[selection]:
                continue
            pattern = re.compile(rb"\b" + re.escape(render(*local[selection])) + rb"\b")
            source, count = pattern.subn(render(*wanted[selection]), source)
            if count != 1:
                raise ValueError("Unexpected local Exchange guard template")
        actions.write_bytes(source)
    net, scale = (str(n).encode() for n in local[:2])
    replace = dict(zip((net, scale), (str(n).encode() for n in wanted[:2]), strict=True))
    numbers = re.compile(rb"\b[0-9]+\b")
    counts = Counter(k for k in numbers.findall(original) if k in replace)
    if counts != {net: 3, scale: 2}:
        raise ValueError("Unexpected local Exchange fee template")
    path.write_bytes(numbers.sub(lambda m: replace.get(m[0], m[0]), original))
    return hashlib.sha256(original).hexdigest()


def dispatch(source, folder=None, create=False, *, engine=ENGINE, history=None, trace=None, compare=False,
             requests=None, cover=False):
    if engine not in ("market", "market-factory", ENGINE):
        raise ValueError("Expected a Market fee profile")
    model = engine != ENGINE
    factory = engine == "market-factory"
    import protocol_package as package
    files = package.selected(engine, source, model=model)
    wanted, local = operands(files, model=model)
    fee = dict(net=wanted[0], scale=wanted[1])
    if model:
        strict, amount, payout, low, high = wanted[2:]
        sales = dict(minEth=">" if low else ">=", maxTokens="<" if high else "<=")
        comparison = ">" if payout else ">="
        payment = dict(comparison=">" if strict else ">=", amount=amount,
                       effectiveMinimum=max(1, amount + strict))
    if wanted == local:
        if folder is None:
            print(f"Swap fee  1 - {wanted[0]}/{wanted[1]}")
            if model:
                print(f"Initial payment  {payment['effectiveMinimum']} wei minimum")
                print(f"ETH input payout  tokens {comparison} minTokens (1 on receive)")
                print(f"Token sales  eth {sales['minEth']} minEth, sold {sales['maxTokens']} maxTokens")
            return package.explain(engine, files)
        report = package.replay_reference(engine, source, folder, create, model=model, history=history,
                                          trace=trace, compare=compare, requests=requests, cover=cover)
        report["swapFee"] = fee
        if model:
            report["initialPayment"] = payment
            report["ethInputPayout"] = comparison
            report["tokenSaleBounds"] = sales
        return report
    if os.environ.get("HENCE_MARKET_SPECIALIZED"):
        raise ValueError("Rebuilt Market model disagrees with selected parameters")

    # Factory and direct histories use the same local exchange templates.
    workspace = "market" if factory else engine
    with pool_workspace.isolated(workspace, folder, lambda root: configure(root, wanted, local)) as (root, run):
        args = ["--engine", engine]
        if folder is None:
            command = "explain"
            if model:
                args += ["--trust", "native"]
        else:
            if model:
                # Rebuild the reference images from the local templates.
                # The independently constructed goal still names the user
                # sources and literal images. No package code enters Lake.
                if local[:2] != wanted[:2]:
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
        output = run("scripts/hence_alpha.py", command, source.absolute(), *args,
                     extra_env={"HENCE_MARKET_SPECIALIZED": "1"})
        if folder is None:
            details = output[output.index("Swap fee  "):]
            print(details, end="")
            return
        report = json.loads(output.splitlines()[-1])
        scope = "Market.ModelDelivery" if model else "market-linked-slices"
        if factory:
            import verify_atomic_factory
            scope = verify_atomic_factory.scope(requests is not None, cover)
        if report["swapFee"] != fee or report["scope"] != scope or report["trust"]["policy"] != "native":
            raise ValueError("Unexpected specialized verifier result")
        if model and report["initialPayment"] != payment:
            raise ValueError("Unexpected specialized initial payment")
        if model and report["ethInputPayout"] != comparison:
            raise ValueError("Unexpected specialized ETH input payout")
        if model and report["tokenSaleBounds"] != sales:
            raise ValueError("Unexpected specialized token sale bounds")
        if cover:
            package.require_coverage(report.get("coverage"))
        return report
