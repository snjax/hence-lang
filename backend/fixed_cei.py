"""Propose a publication point for a Fixed action. Lean rechecks the final image."""
from dataclasses import dataclass, replace

from . import bucket, fixed_sends, fixed_update_image, generate


@dataclass(frozen=True)
class Decision:
    kind: str
    reason: str


def decide(call, targets=None):
    """Only a strict acknowledgment may depend on the child after publication."""
    steps = (call, *call.following)
    if targets and any(s.target not in targets or s.before or
                       any(a not in fixed_sends.SOURCES for a in s.args) for s in steps):
        return Decision("mutex", "missing literal target or unsupported operands")
    if (call.following and not targets) or call.reads:
        return Decision("mutex", "multiple interactions or a result-dependent continuation")
    if call.before or call.caller is not None or call.errors or call.sender_base is not None:
        return Decision("mutex", "precondition or indexed effect requires guarded replay")
    if call.effect or not call.writes:
        return Decision("mutex", "no independent SSTORE dominating the interaction")
    if any(slot in {s.target for s in steps} for slot, _ in call.writes):
        return Decision("mutex", "publication changes the target")
    if any(t != "uint256" for t in call.types) or any(
            not src.startswith("arg") and src != "sender" for _, src in call.writes):
        return Decision("mutex", "requires additional ABI or value checks")
    if targets:
        return Decision("publish", "closed graph of pinned code")
    return Decision("publish", "entire local result precedes one checked CALL")


def eligible(updates, getters, remotes, sends, targets=None):
    # No foreign view, implicit dynamic alias or guarded sibling is allowed
    # in this profile. Do not bypass a lock acquired by another method.
    return bool(sends and not updates.rows and not remotes
                and all(r.count is None for r in getters.rows)
                and all(decide(fixed_sends.Send.parse(row), targets).kind == "publish" for row in sends))


def compile_runtime(updates, getters, methods, remotes, sends, plan, *,
                    expected_calls=None, call_weights=None, match_code=None, targets=None):
    if not eligible(updates, getters, remotes, sends, targets):
        raise ValueError("cannot certify an unlocked publication for this method set")
    image = generate.Image()
    names = {name: f"arm{i}" for i, name in enumerate(methods)}

    def arm(name, checks=""):
        tag, n, _ = methods[name]
        image.emit(bucket.fixed_gate(names[name], tag, n))
        image.emit(checks)

    getters.emit(arm, image.emit, arg="4 LOAD", reject="@reject JUMPI",
                 reply="0 STORE MSIZE 0 RETURN")
    for row in sends:
        call = fixed_sends.Send.parse(row)
        arm(call.name)
        for slot, src in call.writes:
            operand = "CALLER" if src == "sender" else f"{4 + 32 * int(src[3:])} LOAD"
            image.emit(f"{operand} {slot} SSTORE")
        if targets:
            for step in (call, *call.following):
                image.emit(f"{step.tag} 0 STORE")
                for i, arg in enumerate(step.args, 1):
                    image.emit(f"{fixed_sends.SOURCES[arg]} {i*32} STORE")
                size = 4 + 32 * len(step.args)
                image.emit(f"32 0 {size} 28 0 {targets[step.target]} {fixed_sends.DIRECT}")
            image.emit("STOP")
            continue
        # Reuse the strict ABI codec. No helper, release, or local commit
        # follows its acceptance branch. Explicit STOP is part of the proof.
        fixed_sends.emit([replace(call, writes=())], lambda name: None, image.emit,
                         done="STOP", inline=True)
    linked = fixed_update_image._link(image, methods, names, expected_calls, match_code, plan,
                                      call_weights, guarded=False)
    if not linked or match_code is not None and linked[0] != match_code:
        raise ValueError("CEI runtime byte mismatch")
    code, mode, arms, encoding, tags = linked
    ids = tuple(i for i, name in enumerate(methods) if not methods[name][2])
    return fixed_update_image.Runtime(code, mode, arms, (), encoding=encoding, send_indices=ids,
                                      dispatch_tags=tags, guarded=False)


def selective(updates, getters, methods, remotes, sends, plan, writes):
    """Propose per-entry guards. The verifier derives exemptions from the final SSTORE frame."""
    from . import fixed_remote
    exposed = {r.name for r in getters.rows if r.count is None and r.slot not in writes}
    if (not exposed or updates.rows or any(r.count is not None for r in getters.rows)
            or not (sends or any(r["output"] is not None for r in remotes))):
        return None
    reads = tuple(fixed_remote.Read.parse(r) for r in fixed_remote.plans(remotes))
    calls = tuple(fixed_sends.Send.parse(r) for r in sends)
    body, names = fixed_update_image._body(
        updates, getters, methods, reads, calls, lock_local=True, open_getters=exposed,
        inline_reads=True, inline_calls=True)
    code, mode, arms, encoding, tags = fixed_update_image._link(
        body, methods, names, None, None, plan, None, guarded=False)
    # Only trace extraction skips the 5-byte test. The checker starts at the
    # actual dispatch destination, and validates the test and its rejection path.
    paths = tuple((tag, pc, start + (0 if name in exposed else 5), size)
                  for name, (tag, pc, start, size) in zip(methods, arms, strict=True))
    ids = {name: i for i, name in enumerate(methods)}
    return fixed_update_image.Runtime(
        code, mode, paths, (), remote_indices=tuple(sorted(ids[r.name] for r in reads)),
        encoding=encoding, send_indices=tuple(sorted(ids[r.name] for r in calls)),
        dispatch_tags=tags, guarded=False)
