"""Summarize fresh Auto checks. Never consume this record as evidence."""
from collections import Counter
from hashlib import sha256
import json

from delivery_closure import policy as statement_policy
from verify_fixed import ROOT
from verify_inventory import obj


def digest(raw):
    return sha256(raw).hexdigest()


def receipt(policy, audit):
    if not policy:
        if audit not in (None, "kernel"):
            raise ValueError("unexpected trust report in kernel replay")
        return {"policy": "kernel"}
    if not isinstance(audit, dict) or audit["policy"] != policy:
        raise ValueError("trust policy differs across Auto checks")
    providers = Counter(row["provider"] for row in audit["additional"])
    return dict(policy=policy, providers=dict(providers), sha256=digest(obj(audit)))


def inventory(key):
    roots = statement_policy(key)
    modules = {m: digest((ROOT / (m.replace(".", "/") + ".lean")).read_bytes())
               for m in set.union(*roots.values())}
    sources = {k: sorted(v) for k, v in roots.items()}
    return dict(profile=key, roots=sorted(roots), modules=len(modules),
                sha256=digest(obj(dict(roots=sources, sources=modules))))


def summarize(raw, init, runtime, manifest, profile, policy, delivery, limits, paths, *, stored):
    # The manifest hashes the encoded hex files. These additional hashes bind
    # reports to the decoded code bytes, including a supplementary gas proof.
    files = json.loads(manifest)
    hashes = {name + "Sha256": digest(blob) for name, blob in
              (("source", raw), ("creation", init), ("runtime", runtime))}
    trust = {"delivery": receipt(policy, delivery)}
    expected = {name: digest(b"0x" + blob.hex().encode() + b"\n")
                for name, blob in (("runtime.hex", runtime), ("creation.hex", init))}
    expected["source.hence"] = hashes["sourceSha256"]
    if any(files[key] != value for key, value in expected.items()):
        raise ValueError("Auto manifest describes a different deployment")
    if files.get("trust.json") != trust["delivery"].get("sha256"):
        raise ValueError("Auto delivery trust digest mismatch")

    indexed = profile in ("relation", "relation-batch")
    factory = profile not in ("Deploy", "relation")
    if indexed and (limits is not None or stored):
        raise ValueError("indexed Auto has no certified numeric gas profile")
    base = "auto-" + profile
    reports = {"delivery": inventory(base + ("-gas" if stored else ""))}
    if stored and limits is None:
        raise ValueError("missing Auto package gas report")

    def proved(theorem):
        return dict(status="proved", theorem=theorem)

    obligations = dict(
        binding=proved("Hence.Request.Delivery"),
        uniqueState=proved("DSL.Contract.Determined"),
        dispatch=proved("IR.Auto.WorldSpec"),
        trailingData=proved("IR.Auto.Extension.SameReceipt"),
        writes=proved("IR.Auto.Footprint"),
        rollbackAndNoCalls=proved("IR.Auto.WorldPost"),
        history=proved("IR.Auto.Lifecycle.Factory" if factory else "IR.Auto.Lifecycle.Plain"),
        fundedOutcome=dict(status="open", requires="--gas"),
        reachableEntries=dict(status="open", requires="--cover or --paths"),
    )
    if indexed:
        relation = "IR.Auto.Relation."
        obligations.update(
            dispatch=proved(relation + ("WorldSpecWith" if factory else "WorldSpec")),
            writes=proved(relation + ("JointWrites" if factory else "Writes")),
            rollbackAndNoCalls=proved(relation + "Lifecycle.Step"),
            history=proved(relation + "Lifecycle." + ("Factory" if factory else "Plain")),
            allocation=dict(status="conditional", theorem=relation + "Required",
                            premises=["space for any previously unassigned second key needing a positive value"]))
    if limits is not None:
        if (limits["sourceSha256"] != hashes["sourceSha256"] or
                limits["runtimeSha256"] != hashes["runtimeSha256"] or
                limits["creation"]["initSha256"] != hashes["creationSha256"]):
            raise ValueError("Auto gas proof describes a different deployment")
        trust["gas"] = receipt(policy, limits["trust"])
        if stored and trust["gas"] != trust["delivery"]:
            raise ValueError("Auto package gas trust mismatch")
        if not stored:
            reports["supplementaryGas"] = inventory(base + "-gas")
        obligations["fundedOutcome"] = dict(
            status="conditional", theorem="IR.Auto.Fulfilled",
            premises=["decoded method", "frame gas >= methods[method]"],
            methods=limits["methods"], unmatched=limits["unmatched"])
        obligations["creationBudget"] = dict(
            status="conditional", theorem="IR.Auto.CreationGas" if profile == "Deploy" else "IR.Auto.ConstructorGas",
            premises=["zero value", "160-bit sender", "exact ABI argument width",
                      "gas >= base + Deployment.accessFee access"],
            base=limits["creation"]["gas"], inputs=limits["creation"]["inputs"])
    elif indexed:
        for key in ("fundedOutcome", "creationBudget"):
            obligations[key] = dict(status="open", requires="indexed numeric gas proof")
    else:
        obligations["creationBudget"] = dict(status="open", requires="--gas")
    if paths is not None:
        if any(paths[k] != value for k, value in hashes.items()):
            raise ValueError("Auto entry paths describe a different deployment")
        trust["paths"] = receipt(policy, paths["trust"])
        reports["paths"] = inventory("paths-factory" if factory else "paths")
        witness = paths["witness"]
        if not witness["paths"] or any(not path for path in witness["paths"].values()):
            raise ValueError("missing Auto entry path")
        if limits is not None and witness["paths"].keys() != limits["methods"].keys():
            raise ValueError("Auto entry sets differ")
        obligations["reachableEntries"] = dict(
            **proved("IR.Auto.Reach.Covers"), witnessSha256=digest(obj(witness)),
            steps={name: len(row) for name, row in witness["paths"].items()})
    return dict(schema="hence.auto.conformance.v1", profile=reports["delivery"]["profile"],
                inventories=reports, toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                fork="Cancun", **hashes, manifestSha256=digest(manifest),
                abiSha256=files["abi.json"], layoutSha256=files["plan.json"],
                scope=dict(frame="IR.Auto.WorldReady; entered direct frames only",
                           creation="canonical arguments, zero value, vacant non-precompile target",
                           history="finite direct entered frames after successful installation",
                           suffix="decoded static ABI requests at equal frame gas",
                           excluded=["transaction inclusion", "address derivation", "parent effects"]),
                trust=trust, obligations=obligations)
