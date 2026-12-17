"""Cross-check forecast-based dispatch against all supported index slices on fixed bodies."""
import argparse
from pathlib import Path
from unittest.mock import patch

import project_market as pm
import fixed_pair_certificate
from backend import bucket, fixed_dispatch as fd, fixed_remote, fixed_update_image as fi


def audit(body, methods, names, ctor, profile, opts, target):
    tags = [tag for tag, _, _ in methods.values()]
    weights = fd.profile(methods, profile["call_weights"])
    volume = sum(weights.values())
    guarded = opts.get("guarded", True)
    mixed = opts["mixed_jumps"]
    # Generate candidates independently of the dispatcher's frontier filters.
    # For these projects every weighted selector is a known ABI method.
    assert set(tags) == set(weights)
    choices = []
    if fd.linear_fits(len(tags)):
        ranked = sorted(tags, key=lambda t: -weights[t])
        for width in (1, 2):
            choices.append(fi._assemble(body, methods, names, ranked, "high", width, guarded, mixed))
    for mode in bucket.MODES:
        ranked = fd.chain_order(tags, mode, weights=weights)
        choices.append(fi._assemble(body, methods, names, ranked, mode, 0, guarded))
    assert all(len(image[0]) <= 24576 for image in choices)
    for count in sorted({0, profile["expected_calls"], 100, 500, 1000, 5000, 100000}):
        def cost(image):
            code, mode, _, encoding, order = image
            routing = fd.routing(order, mode, encoding, weights)
            return volume * fd.deployment(code, ctor) + count * routing, routing

        chosen = fi._link(body, methods, names, count, None, ctor, profile["call_weights"],
                          guarded, mixed, opts["place_methods"])
        if count == profile["expected_calls"]:
            assert chosen[0] == target
        minimum = min(map(cost, choices))
        assert cost(chosen) == minimum, (count, cost(chosen), minimum)
        code, mode, _, encoding, _ = chosen
        print(count, encoding, mode, len(code), fd.deployment(code, ctor), f"{minimum[1]}/{volume}")


def check(name, package):
    plan = pm.fixed_project.read(pm.EXAMPLES / (name + ".json"))
    paths, _, info = pm.checked_images(package, plan, pm.liq.MARKET if name.startswith("Market") else pm.liq.SHARE)
    assert info["history"]["sha256"] == plan.history.digest
    views = pm.fixed_project.views
    for i, (part, path, src) in enumerate(zip(pm.PARTS, paths, plan.paths, strict=True)):
        profile = info["history"]["forecasts"][part]
        opts = plan.profiles["providers" if i else "client"]
        ctor, getters, updates, methods, _, remotes, sends, _ = views.propose(views.prelude(src), src.stem)
        copies = plan.indices.count(i) if i else 1
        expected = pm.fixed_project.fixed_project_history.forecast(plan.history.requests[i], copies, methods)
        assert profile == expected, f"{part} forecast differs from history"
        ctor = dict(ctor, allow_suffix=False)
        common = dict(getters=getters, methods=methods, order=list(methods),
                      remotes=list(fixed_remote.plans(remotes)), sends=sends, creation_plan=ctor)
        target = pm.code(path)[1]
        selected = []
        link = fi._link

        def capture(body, methods, names, *args, **kwargs):
            image = link(body, methods, names, *args, **kwargs)
            if image and image[0] == target:
                selected[:] = [body, methods, names]
            return image

        with patch.object(fi, "_link", capture):
            assert fi.compile_runtime(updates, **common, **profile, **opts).code == target
        guarded = not (i and fixed_pair_certificate.direct(target))
        assert fi.compile_runtime(updates, **common, guarded=guarded, match_code=target).code == target
        print(src.stem, "calls encoding index runtimeBytes variableDeploy gasPerRoute")
        audit(*selected, ctor, profile, opts, target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", choices=("MarketLeanOps", "PoolLeanOps"))
    parser.add_argument("package", type=Path)
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    check(args.name, args.package)
