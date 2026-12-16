"""Coalesce terminal writes while retaining every selected method's own operands."""
from types import SimpleNamespace
from unittest.mock import patch

import fixed_views
from backend import fixed_continuations as tails, fixed_update_image, fixed_updates, generate, lift_remote


def blocks(*bodies, fallthrough=False):
    src = generate.Image()
    groups = []
    for i, body in enumerate(bodies):
        call = SimpleNamespace(name=f"m{i}", following=[], writes=True, effect=None)
        groups.append([(call, ())])
        jump = "" if fallthrough and i == 1 else "JUMP"
        src.emit(f"arm{i}: @accepted{i}_0 @ack {jump} accepted{i}_0: DEST {body}")
    before = src.source.copy()
    out = tails.merge(src, groups)
    assert src.source == before
    return out


def variants():
    write = "CALLER 1 SSTORE 0 0 TSTORE STOP"
    assert not blocks(write, write.replace("1", "2"))
    assert not blocks(write, write, fallthrough=True)
    assert not blocks(write, "1 " + write)
    assert not blocks(write, write.replace("TSTORE", "SSTORE"))
    same, costs = blocks(write, write.removesuffix(" STOP"))
    assert not costs and same.source.count("SSTORE") == 1 and same.source.count("@accepted0_0") == 2
    shared, costs = blocks(write, "DUP4 " + write, "DUP4 " + write, "DUP5 DUP4 " + write)
    assert costs == dict(m1=-12, m2=-12, m3=-12)
    assert shared.source.count("SSTORE") == 1 and shared.source.count("@accepted0_0") == 3
    assert shared.source.count("@accepted1_0") == 2
    assert not blocks("DUP1 @done JUMP", "SWAP1 DUP1 @done JUMP")


def paired():
    methods = {"first": (0xa88f7321, 1, False), "second": (0x71a65f09, 1, False)}
    rows = [dict(name=name, types=["uint256"], target=i, tag=0xabcdef01, args=["arg0"],
                 writes=[[2, "sender"], [3, "arg0"]]) for i, name in enumerate(methods)]

    def build(**kw):
        return fixed_update_image.compile_runtime(fixed_updates.Updates([]), methods=methods, sends=rows, **kw)

    with patch.object(tails, "merge", return_value=None):
        original = build(expected_calls=0)
    merged = build(expected_calls=0)
    assert len(merged.code) < len(original.code)
    for image in (original, merged):
        assert build(match_code=image.code) == image
        for pc in image.body_pc:
            trace = lift_remote.trace(image.code, pc, effects=True, mixed=True)
            assert trace.count(".store") == 2 and trace.count(".move ") == 1
    print(f"Terminal writes, {len(original.code)} → {len(merged.code)} bytes, both images replayed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    variants()
    paired()
