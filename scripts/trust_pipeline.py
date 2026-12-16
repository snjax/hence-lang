"""Pipeline independent Fixed jobs inside trust_suite's private staging directory."""
from concurrent.futures import ThreadPoolExecutor

import fixed_views as views


def pipeline(jobs, prepare, check):
    """Prepare at most one job ahead. Only check may publish, in input order."""
    jobs = iter(jobs)
    try:
        current = next(jobs)
    except StopIteration:
        return
    prepared = prepare(current)
    # The executor also joins the speculative worker if check raises SystemExit.
    # Neither the queue nor the caller holds a Lake lock while waiting.
    with ThreadPoolExecutor(max_workers=1) as worker:
        for following in jobs:
            pending = worker.submit(prepare, following)
            check(current, prepared)
            current, prepared = following, pending.result()
        check(current, prepared)


def fixed_packages(jobs):
    """Build (source, bundle, policy, recheck) jobs, then replay selected bundles.

    The caller owns publication of the whole tree after receipt validation.
    Each replay has private .oleans and can launch lean and leanchecker together.
    The sole concurrent task is a new proposal, never another replay or build.
    """
    jobs = tuple(jobs)
    outputs = {directory.resolve() for _, directory, _, _ in jobs}
    if len(outputs) != len(jobs) or any(outputs.intersection(path.parents) for path in outputs):
        raise ValueError("expected disjoint package directories")
    if len(jobs) < 2 or views.workers() < 2:
        for path, directory, policy, recheck in jobs:
            views.run("build", path, directory, policy)
            if recheck:
                views.run("verify", path, directory, policy)
        return

    programs = {}
    modules = set()
    for path, directory, policy, _ in jobs:
        views.validate("build", path, directory, policy)
        if path not in programs:
            programs[path] = path.read_text()
            modules.update(views.shared_modules(programs[path]))
    # One real, exclusively locked build. All later Lean invocations still take
    # their normal shared locks, including readers from other processes.
    views.build_modules(*views.MIXED, *sorted(modules))

    def prepare(job):
        action, path, directory, policy = job
        if action == "verify":
            views.validate(action, path, directory, policy)
            if path.read_text() != programs[path]:
                raise ValueError(f"changed source {path}")
        return views.generate_package(action, path, directory, policy, programs[path], mixed_built=True)

    def check(job, files):
        action, path, directory, policy = job
        report = views.replay(files, policy)
        views.finish(action, path, directory, policy, files, report)

    # A barrier keeps even the last build ahead of its own recheck. Regenerate
    # each verification proposal and replay all proofs under its original policy.
    pipeline((("build", *job[:3]) for job in jobs), prepare, check)
    pipeline((("verify", *job[:3]) for job in jobs if job[3]), prepare, check)
