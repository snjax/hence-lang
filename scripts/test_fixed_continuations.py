"""Coalesce terminal writes while retaining every selected method's own operands."""
from types import SimpleNamespace
from unittest.mock import patch

import fixed_views
from backend import fixed_continuations as tails, fixed_update_image, fixed_updates, generate, lift_remote


def blocks(*bodies, fallthrough=False, attach=False):
    src = generate.Image()
    groups = []
    for i, body in enumerate(bodies):
        call = SimpleNamespace(name=f"m{i}", following=[], writes=True, effect=None)
        groups.append([(call, ())])
        jump = "" if fallthrough and i == 1 else "JUMP"
        src.emit(f"arm{i}: @accepted{i}_0 @ack {jump} accepted{i}_0: DEST {body}")
    before = src.source.copy()
    out = tails.merge(src, groups, fallthrough=attach)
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
    joined, costs = blocks(write, "DUP4 " + write, "DUP4 " + write, "DUP5 DUP4 " + write, attach=True)
    assert costs == dict(m1=-1, m2=-1, m3=-12)
    assert joined.source.count("SSTORE") == 1 and joined.source.count("@accepted0_0") == 2
    assert "accepted1_0: DEST DUP4 accepted0_0: DEST" in " ".join(joined.source)
    assert not blocks(write, "DUP4 " + write, fallthrough=True, attach=True)
    assert not blocks(write, "1 " + write, attach=True)
    last, costs = blocks("DUP4 " + write, write.removesuffix(" STOP"), attach=True)
    assert last.source[-3:] == ["0", "0", "TSTORE"] and costs == {"m0": -1}


def mixed(reads):
    """Extra read results change the depth of the word needed at the shared write."""
    methods = {"one": (0xa88f7321, 2, False), "two": (0x71a65f09, 2, False)}

    def row(name, n):
        read = dict(target=1, tag=0xdef, args=["self"])
        pay = dict(target=0, tag=0xabc, args=["sender", "self", "arg0"])
        steps = [read] * n + [pay, dict(pay, target=1)]
        return dict(name=name, types=["uint256"] * 2, **steps[0], writes=[], reads=list(range(n)),
                    following=steps[1:], senderBase=3, before=[["lt", ["lit", 0], ["slot", 2]]],
                    effect=dict(logs=[], tests=[["add", ["slot", i], ["arg", 0]] for i in (3, 2)],
                                writes=[[2, ["temp", 1 + n]], [3, ["temp", n]]]))

    def build(**kw):
        rows = [row("one", 0), row("two", reads)]
        return fixed_update_image.compile_runtime(fixed_updates.Updates([]), methods=methods, sends=rows, **kw)

    separate = build(expected_calls=100)
    joined = build(expected_calls=100, place_methods=True)
    assert len(joined.code) < len(separate.code)
    for image, jumps in ((separate, [3, 5]), (joined, [3, 4])):
        assert build(match_code=image.code) == image
        paths = [lift_remote.trace(image.code, pc, effects=True, mixed=True, arithmetic=True)
                 for pc in image.body_pc]
        assert [path.count(".go ") for path in paths] == jumps
    # Keep both destinations valid but read a different stack word.
    adapter = bytes([0x5b, 0x81 + reads, 0x5b])
    assert joined.code.count(adapter) == 1
    try:
        build(match_code=joined.code.replace(adapter, bytes([0x5b, 0x80 + reads, 0x5b])))
    except ValueError as exc:
        assert "runtime.hex differs" in str(exc)
    else:
        raise AssertionError("changed stack depth accepted")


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
    for reads in (1, 2):
        mixed(reads)
