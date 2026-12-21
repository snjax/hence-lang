"""Select a scalar image by replaying weighted Cancun transactions, then certify it."""
from contextlib import contextmanager
from hashlib import sha256
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import auto
import auto_layouts
import auto_workload
import verify_auto as checker


@contextmanager
def sandbox():
    """Use the same local, pinned benchmark node and gas schedule self-test."""
    if not __debug__:
        raise ValueError("benchmark self-tests require Python assertions")
    original = sys.path[:]
    path = os.environ.get("PATH", "")
    try:
        sys.path.insert(0, str(checker.ROOT / "bench"))
        from run import chain, check_gas_schedule, isolated, toolchain
        version, digest, *_ = toolchain.TOOLS["anvil"]
        toolchain.verify(toolchain.BIN / "anvil", digest)
        os.environ["PATH"] = f"{toolchain.BIN}{os.pathsep}{path}"
        with chain.anvil() as rpc:
            check_gas_schedule(rpc)
            yield rpc, isolated, dict(hardfork="Cancun", anvil=version, sha256=digest)
    finally:
        sys.path[:] = original
        os.environ["PATH"] = path


def send(rpc, tx):
    ok, output = rpc.query(tx)
    receipt = rpc.send(tx)
    trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
    if (receipt["status"] != hex(int(ok)) or trace.get("output", "0x") != output or
            trace.get("error") != (None if ok else "execution reverted") or trace.get("calls")):
        raise ValueError("transaction failed receipt, output or scalar trace check")
    logs = [{k: l[k] for k in ("address", "data", "topics")} for l in receipt["logs"]]
    return int(receipt["gasUsed"], 16), receipt["contractAddress"], dict(
        result="success" if ok else "revert", output=output, logs=logs)


GAS = 12_000_000


def measure(rpc, users, profile, creation, image):
    gas, address, init = send(rpc, {"from": users[profile["creator"]], "gas": hex(GAS),
                                    "data": "0x" + creation.hex()})
    if (init["result"] != "success" or init["output"] != "0x"+image.runtime.hex() or
            rpc.call("eth_getCode", address, "latest") != init["output"]):
        raise ValueError("deployment did not install the exact runtime")

    def state():
        fields = {k: int(rpc.call("eth_getStorageAt", address, f"0x{v:064x}", "latest"), 16)
                  for k, v in image.slots.items()}
        for k, v in image.wide.items():
            fields[k] += int(rpc.call("eth_getStorageAt", address, f"0x{v:064x}", "latest"), 16) << 256
        state = dict(balance=int(rpc.call("eth_getBalance", address, "latest"), 16), fields=fields)
        if image.packing:
            state["words"] = fields.copy()
            for p in image.packing:
                high, fields[p.low] = divmod(fields[p.low], p.radix)
                fields[p.high] = high + p.bias
        return state

    observed = dict(address=address, initial=state(), logs=init["logs"], calls={})
    totals = dict(deploy=gas * profile["deployWeight"], success=0, revert=0)
    paid = {}
    for name, case in profile["calls"].items():
        paid[name], _, outcome = send(rpc, {"from": users[case["sender"]], "gas": hex(GAS),
                                             "to": address, "data": case["input"], "value": hex(case["value"])})
        if (case["expect"] not in (None, outcome["result"]) or
                case["output"] not in (None, outcome["output"])):
            raise ValueError(f"call {name} does not match expected outcome or output")
        totals[outcome["result"]] += case["weight"] * paid[name]
        observed["calls"][name] = dict(outcome, state=state())
    return observed, dict(deploy=gas, gas=paid, weighted=totals, total=sum(totals.values()))


def proposals(tags, calls):
    # The selector frequencies are hints. Only actual receipts decide the winner.
    weights = dict.fromkeys(tags, 0)
    for item in calls.values():
        tag = int.from_bytes(bytes.fromhex(item["input"][2:10]).ljust(4, b"\0"), "big")
        if tag in weights:
            weights[tag] += item["weight"]
    sys.path.insert(0, str(checker.ROOT))
    try:
        from backend import bucket
    finally:
        sys.path.pop(0)
    routers = [None]
    if len(tags) <= 8:
        routers.extend(("linear", "compact", "fused", "local", "grouped"))
    for metric in ("sum", "bytes", "unknownMax"):
        try:
            mode = bucket.choose(tags, False, weights, metric, sized_arms=True, max_depth=6)
        except ValueError:
            continue
        if mode not in routers:
            routers.append(mode)
    for early in (False, True):
        for router in routers:
            label = ("default" if router is None else str(router)) + ("-early" if early else "")
            yield label, dict(router=router, early_exits=early)
            if router in ("compact", "fused", "local", "grouped"):
                yield label + "-hot", dict(router=router, weights=weights, early_exits=early)


def rejected_arguments(parsed, profile, reference):
    """Collect weighted, ABI-sized failures with empty revert data."""
    inputs = dict(zip(parsed["selectors"], (m["inputs"] for m in parsed["ast"]["contract"]["methods"])))
    samples = {}
    for name, call in profile["calls"].items():
        outcome = reference["calls"][name]
        if not call["weight"] or call["value"] or outcome["result"] != "revert" or outcome["output"] != "0x":
            continue
        data = bytes.fromhex(call["input"][2:])
        tag = int.from_bytes(data[:4], "big")
        if tag in inputs and len(data) >= 4 + 32*len(inputs[tag]):
            words = tuple(int.from_bytes(data[p:p+32], "big") for p in range(4, 4 + 32*len(inputs[tag]), 32))
            samples.setdefault(tag, []).append(words)
    return samples


def digest(data):
    return sha256(data).hexdigest()


def select(tmp, raw, parsed, workload, *, pack=False, auto_pack=False):
    if pack and auto_pack:
        raise ValueError("--auto-pack and --pack are mutually exclusive")
    generated = workload is None
    if generated:
        if not auto_pack:
            raise ValueError("missing workload")
        workload = auto_layouts.samples(raw, parsed)
    with sandbox() as (rpc, isolated, node):
        users = rpc.call("eth_accounts")[:10]
        profile = auto_workload.decode(workload, parsed, users, raw)
        reference, base = None, None
        results, skipped, seen, layouts = {}, {}, {}, {}
        routers = list(proposals(parsed["selectors"], profile["calls"]))

        settings = {}

        def rank(label):
            return results[label]["total"], results[label]["runtimeBytes"]

        def search():
            for label, options in routers:
                yield "default", label, dict(options, pack=pack)
            if not generated and base.preload:
                # A hot first method can make the original order cheaper.
                # Keep both orders available with both rejection strategies.
                yield "default", "original", dict(balance=False, pack=pack)
                # Changing only the guard adds a byte or two. The saved
                # selector walk must repay that on the supplied transactions.
                yield "default", "precheck", dict(router="precheck", pack=pack)
                yield "default", "precheck-original", dict(router="precheck", balance=False, pack=pack)
            if auto_pack:
                for scheme, params in auto_layouts.proposals(parsed, base, profile["calls"]):
                    for label, options in routers:
                        yield scheme, scheme + "-" + label, dict(options, **params)

            # One extra proposal on the best measured layout and router.
            # Pay for its additional guard only when the full trace wins.
            if not generated and (samples := rejected_arguments(parsed, profile, reference)):
                best = min(results, key=rank)
                scheme, options = settings[best]
                yield scheme, best + "-preflight", dict(options, failures=samples)

            # Sharing a write suffix trades deployment bytes for an extra
            # forward jump. Let measured receipts decide the tradeoff.
            if not generated and profile["deployWeight"]:
                best = min(results, key=rank)
                scheme, options = settings[best]
                yield scheme, best + "-tail", dict(options, tails=True)

            # With mixed ABI widths, a selector mask can be cheaper on
            # successful calls but postpones short-input rejection. Keep
            # the original winner and also price both CALLVALUE strategies.
            tags = parsed["selectors"]
            widths = {len(m["inputs"]) for m in parsed["ast"]["contract"]["methods"]}
            if not generated and len(tags) <= 8 and all(tags) and len(widths) > 1:
                groups = [k for k, (_, opts) in settings.items() if opts.get("router") == "grouped"]
                # Smaller gates can fit the entry budget even when every
                # grouped proposal failed. Reuse the best layout in that case.
                best = min(groups or results, key=rank)
                scheme, options = settings[best]
                yield scheme, best + "-filtered", dict(options, router="filtered")
                yield scheme, best + "-filtered-value", dict(options, router="value")

        for scheme, label, options in search():
            path = tmp / label
            path.mkdir()
            try:
                auto.prepare(path, raw, parsed, **options)
            except ValueError as exc:
                if label == "default":
                    raise
                skipped[label] = str(exc)
                continue
            image = checker.checked_image(path, parsed)
            bare = checker.literal(path, "creation.hex", 49152)
            creation = bare + bytes.fromhex(profile["arguments"][2:])
            if base is None:
                base = image
            layout = dict(slots=image.slots, packing=[vars(p) for p in image.packing])
            if image.wide:
                layout["wide"] = image.wide
            if (layouts.setdefault(scheme, layout) != layout or image.derived != base.derived or
                    (scheme == "default" and image.packing != base.packing) or
                    (scheme != "default" and image.packing != options["pinned"].packing)):
                raise ValueError(f"{label} differs from the requested layout")
            key = scheme, creation, image.runtime
            if key in seen:
                if "failures" not in options and not options.get("tails"):
                    skipped[label] = "identical to "+seen[key]
                continue
            seen[key] = label
            settings[label] = scheme, options
            with isolated(rpc):
                observed, price = measure(rpc, users, profile, creation, image)
            if auto_pack:
                observed = auto_layouts.observations(observed)
            if reference is None:
                reference = observed
            if observed != reference:
                raise ValueError(f"{label} differs from default outcomes, logs or decoded storage")
            results[label] = dict(price, router=image.mode, runtimeBytes=len(image.runtime),
                                  initBytes=len(creation), creationSHA256=digest(bare),
                                  deployInputSHA256=digest(creation), runtimeSHA256=digest(image.runtime),
                                  planSHA256=digest((path / "plan.json").read_bytes()))
            if auto_pack:
                results[label]["layout"] = scheme
    winner = min(results, key=rank)
    report = dict(version=1, node=node, gasLimit=GAS, accounts=users,
                  sourceSHA256=digest(raw), workloadSHA256=digest(workload),
                  sequence=list(profile["calls"]), profile=profile, observed=reference,
                  candidates=results, skipped=skipped, winner=winner)
    if auto_pack:
        report.update(version=2, layouts=layouts, generated=generated,
                      maxPackedLayouts=auto_layouts.MAX_PACKED)
    return tmp / winner, report


def explain(report):
    winner, rows = report["winner"], report["candidates"]
    best, base = rows[winner], rows["default"]
    print(f"Selected  {winner} ({best['router']}, {best['runtimeBytes']} bytes) from {len(rows)} images")
    if "layouts" in report:
        mode = "generated ABI samples" if report["generated"] else "explicit workload"
        print(f"Layout    {best['layout']} of {len(report['layouts'])} ({mode})")
    width = max(map(len, ["Transaction"] + report["sequence"]))
    print(f"{'Transaction':<{width}}  default   selected     weight  path")
    print(f"{'deploy':<{width}} {base['deploy']:8}   {best['deploy']:8} {report['profile']['deployWeight']:10}")
    for name in report["sequence"]:
        path = report["observed"]["calls"][name]["result"]
        weight = report["profile"]["calls"][name]["weight"]
        print(f"{name:<{width}} {base['gas'][name]:8}   {best['gas'][name]:8} {weight:10}  {path}")
    for group in ("deploy", "success", "revert"):
        print(f"Weighted {group:<7}  {base['weighted'][group]} -> {best['weighted'][group]}")
    print(f"Weighted total    {base['total']} -> {best['total']} gas, saving {base['total']-best['total']}", flush=True)


def run(source: Path, folder: Path, workload: Path | None, *, verify, trust=None, candidate=None,
        pack=False, auto_pack=False, gas=False, cover=None):
    raw = source.read_bytes()
    profile = workload.read_bytes() if workload is not None else None
    record = folder.with_name(folder.name+".gas.json")
    if verify:
        if record.is_symlink() or not record.is_file():
            raise ValueError("missing workload report")
    else:
        for path in (folder, record):
            if path.exists() or path.is_symlink():
                raise ValueError(f"output already exists at {path}")
        folder.parent.mkdir(parents=True, exist_ok=True)
    parsed = checker.parse(raw) if verify else auto.frontend(raw, candidate)
    with TemporaryDirectory(dir=folder.parent) as work:
        if verify and not auto_pack:
            pack = bool(checker.checked_image(folder, parsed).packing)
        winner, report = select(Path(work), raw, parsed, profile, pack=pack, auto_pack=auto_pack)
        explain(report)
        data = checker.obj(report)
        if verify:
            if record.read_bytes() != data:
                raise ValueError("workload report differs from fresh replay")
            for name in ("creation.hex", "runtime.hex", "plan.json", "source.hence", "abi.json"):
                if (folder / name).read_bytes() != (winner / name).read_bytes():
                    raise ValueError(f"selection does not match delivered {name}")
            checker.audit(folder, raw, parsed, trust=trust, gas=gas, cover=cover)
        else:
            # No proof is inferred from sampling. Only publish the selected image
            # after the same independent bytecode replay as an ordinary package.
            checker.audit(winner, raw, parsed, create=True, trust=trust, gas=gas, cover=cover)
            tmp = Path(work) / "report"
            tmp.write_bytes(data)
            winner.rename(folder)
            tmp.rename(record)
    print(f"Gas report  {record}")
