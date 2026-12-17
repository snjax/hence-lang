"""Standalone checks of Fixed routing, external request encoding and lifted hints."""
from hashlib import sha256
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import fixed, fixed_dispatch, fixed_formula, fixed_prefix, fixed_remote, fixed_sends, fixed_update_image
from backend import fixed_updates, lift, lift_remote
from backend.fixed_update_image import compile_runtime


LOCAL = fixed_updates.Updates([dict(name="configure", selector=0x33445566, types=["uint256"],
                                   tests=[], writes=[[3, ["arg", 0]]], logs=[])])
GETTERS = fixed.Getters.parse([["cached", 0, "uint256", None]])
LOCAL_METHODS = {"configure": (0x33445566, 1, False), "cached": (0x21222324, 0, True)}
FUNDS = dict(name="funds", target=3, tag=0x70a08231, args=["self"], output=None)
SYNC = dict(name="sync", target=5, tag=0x18160ddd, args=[], output=0)
METHODS = {"funds": (0x12345678, 0, True), "sync": (0x22345679, 0, False)}


def read_helper(reject):
    return bytes.fromhex(f"5b5afa1560{reject:02x}573d60201860{reject:02x}575f519056")


def remote_only(reads, methods=METHODS):
    return compile_runtime(fixed_updates.Updates([]), methods=methods, remotes=reads)


def send_image(count, slots, sizes, *, separate=False, record=False, distinct=False, **kwargs):
    # Both changing and constant operands. The first argument can stay in
    # memory throughout a sequence even though CALL overwrites word zero.
    steps = [dict(target=i % slots, tag=0xAABBCC00+i,
                  args=["sender"] + ["self"] * (i % sizes)) for i in range(count)]
    rows = [dict(step, name=f"call{i}", types=[], writes=[[7 + (i if distinct else 0), "sender"]] if record else [])
            for i, step in enumerate(steps if separate else steps[:1])]
    if not separate:
        rows[0]["following"] = steps[1:]
    methods = {r["name"]: (0x11223344+i, 0, False) for i, r in enumerate(rows)}
    return compile_runtime(fixed_updates.Updates([]), methods=methods, sends=rows, **kwargs)


def scale_image(a, b, match=None):
    row = dict(name="scale", types=["uint256"], target=0, tag=0x12345678,
               before=[["mul", a, b]], args=["sender", "temp0"], writes=[])
    return compile_runtime(fixed_updates.Updates([]), methods={"scale": (0x11335577, 1, False)},
                           sends=[row], match_code=match)


def variable_width(**kwargs):
    # Keep the first and third words across STATICCALL. A later extension
    # from two to four arguments must reuse the third word before MSIZE.
    args = [["sender", "self", "sender"], ["self"], ["self", "sender"],
            ["self", "sender", "temp0", "self"]]
    steps = [dict(target=0, tag=0xaabbcc00+i, args=v) for i, v in enumerate(args)]
    row = dict(steps[0], name="vary", types=[], reads=[1], following=steps[1:], writes=[])
    return compile_runtime(fixed_updates.Updates([]), methods={"vary": (0x11223344, 0, False)}, sends=[row], **kwargs)


def mixed_image(counts, **kwargs):
    # Equal read counts share code up to a renaming of the two storage keys.
    rows = []
    for i, n in enumerate(counts):
        read = dict(target=i % 2, tag=0x12345678, args=[])
        send = dict(target=1 - i % 2, tag=0x10203040, args=["temp0"])
        rows.append(dict(read, name=f"swap{i}", types=[], writes=[], reads=list(range(n)),
                         following=[read] * (n-1) + [send]))
    methods = {r["name"]: (0x11223344+i, 0, False) for i, r in enumerate(rows)}
    return compile_runtime(fixed_updates.Updates([]), methods=methods, sends=rows, **kwargs)


def checked_request():
    arg = ["arg", 0]
    val = ["slot", 3]
    return dict(name="redeem", types=["uint256"], target=0, tag=0x12345678,
                before=[["add", val, arg], ["sub", ["temp", 0], arg]],
                args=["sender", "arg0", "temp1"], writes=[],
                effect=dict(tests=[["add", ["temp", 1], val]],
                            writes=[[3, ["temp", 2]]], logs=[]))


def twin(name, a, b, *, count=6):
    # Three reads and two ordinary calls. The two targets and six
    # checked expressions put the old second target at DUP16 on the last call.
    take = dict(target=a, tag=0x1234ab56, args=["self"])
    tests = [["add", ["temp", i+2], ["arg", 0]] for i in range(count)]
    return dict(take, name=name, types=["uint256"], reads=[0, 1, 3], writes=[], following=[
        dict(take, target=b, before=[["lt", ["lit", 0], ["temp", 0]]]),
        dict(target=a, tag=0xa011bb22, args=["sender", "self", "arg0"]),
        take,
        dict(target=b, tag=0xf01bae99, args=["sender", f"temp{count+2}"], before=tests),
    ])


def arithmetic_path(tests, outputs, **kwargs):
    # Read a word, execute the checked bindings, then send selected results.
    send = dict(target=1, tag=0xaabbcc02, before=tests, args=[f"temp{i}" for i in outputs])
    row = dict(name="batch", types=["uint256"], target=0, tag=0xaabbcc01, args=["arg0"],
               reads=[0], following=[send], writes=[])
    return compile_runtime(fixed_updates.Updates([]), methods={"batch": (0x11223344, 1, False)},
                           sends=[row], **kwargs)


def without_mixed_inlining():
    emit = fixed_sends.emit
    return patch.object(fixed_sends, "emit", side_effect=lambda *args, **kw:
                        emit(*args, **(kw | dict(inline_mixed_reads=False))))


def without_last_use():
    emit = fixed_sends.emit
    return patch.object(fixed_sends, "emit", side_effect=lambda *args, **kw:
                        emit(*args, **(kw | dict(last_use=False))))


def arithmetic_cases():
    # name, bindings, final arguments, DUP savings, echo input -> expected words (None = revert)
    a, b, c = (["temp", i] for i in range(3))
    yield "same operands", [["add", a, a], ["mul", b, b]], [2], 2, {
        0: [0], 3: [36], 2**127: None, 2**255: None}
    yield "live until multiply", [["add", a, ["lit", 3]], ["mul", a, b],
                                  ["sub", ["lit", 50], c]], [3], 2, {4: [22], 6: None}
    yield "live twice in call", [["add", a, ["lit", 3]], ["sub", ["lit", 20], b],
                                 ["div", ["lit", 80], c]], [1, 1, 3], 2, {
        13: [16, 16, 20], 17: None, 18: None}
    yield "known divisor", [["add", ["lit", 3], a], ["div", ["lit", 37], b],
                            ["add", c, ["lit", 8]]], [3], 3, {5: [12], 38: [8]}
    yield "later guard", [["add", a, ["lit", 1]], ["lt", ["lit", 0], a], ["le", a, ["lit", 10]],
                          ["div", ["lit", 84], b]], [2], 1, {0: None, 2: [28], 10: [7], 11: None}
    yield "left sub and div", [["sub", a, ["lit", 2]], ["div", b, ["lit", 2]]], [2], 0, {
        9: [3], 1: None}


def deep_path(extra, **kwargs):
    # Retire temp1, keeping the read (temp0) across the whole chain.
    tests = [["add", ["temp", 0], ["lit", 1]], ["add", ["temp", 1], ["lit", 1]]]
    tests.extend(["add", ["arg", 0], ["lit", k+3]] for k in range(extra))
    return arithmetic_path(tests, [0, 2, 2+extra], **kwargs)


def paired_requests(n, *, cached=2, widths=None):
    reads, sends = [], []
    widths = widths or [1] * n
    for i in range(2):
        steps = [dict(target=11 + 3 * ((j + i) % n), tag=0x12345678 + j, args=["self"] * widths[j],
                      before=[] if not j else [["lt", ["lit", 0], ["temp", j - 1]]]) for j in range(n)]
        after = [["add", ["temp", 0 if j == 1 else n + j - 2], ["temp", j]] for j in range(1, n)]
        reads.append(dict(steps[0], name=f"view{i}", output=None, following=steps[1:], after=after,
                          result=["temp", 2 * n - 2]))
        targets = [s["target"] for s in steps[-cached:]] if cached else [99]
        moves = [dict(target=k, tag=0xaabbccdd, args=["temp0"]) for k in targets]
        sends.append(dict(steps[0], name=f"act{i}", types=[], writes=[], reads=list(range(n)),
                          following=steps[1:] + moves))
    methods = {r["name"]: (0x02040506 + j * 0x11111111, 0, j < 2)
               for j, r in enumerate(reads + sends)}
    return dict(remotes=reads, sends=sends, methods=methods)


class RemoteImage(unittest.TestCase):
    def test_shared_formula(self):
        # Two pairs of external endpoints, unrelated selectors and constants.
        # Each action measures a fresh delta. The views take a calldata input.
        def plans(change=""):
            data = paired_requests(2)
            for row in data["remotes"]:
                row.update(inputs=1, types=["uint256"], result=["temp", 4], after=[
                    ["mul", ["arg", 0], ["lit", 73]],
                    ["mul", ["temp", 2], ["temp", 0]],
                    ["add", ["temp", 3], ["temp", 1]]])
            for row in data["sends"]:
                first, take, pay = row["following"]
                tests = [["sub", ["temp", 2], ["temp", 0]],
                         ["mul", ["temp", 3], ["lit", 73 + int(change == "fee")]],
                         ["mul", ["temp", 4], ["temp", int(change == "reserve")]],
                         ["add", ["temp", 5], ["temp", 1]]]
                if change == "live":
                    tests.append(["lt", ["temp", 5], ["temp", 6]])
                payout = dict(pay, args=["sender", "temp6"], before=tests)
                row.update(reads=[0, 1, 3], following=[
                    first, take, dict(first, target=row["target"]), payout])
            data["methods"] = {k: (sel, int(view), view) for k, (sel, _, view) in data["methods"].items()}
            return data

        for change in ("fee", "reserve", "live", ""):
            with self.subTest(change=change):
                data = plans(change)
                reads = [fixed_remote.Read.parse(r) for r in data["remotes"]]
                sends = [fixed_sends.Send.parse(r) for r in data["sends"]]
                pairs, _ = fixed_prefix.discover(reads, sends)
                self.assertEqual(len(pairs), 1)
                shared, delta = fixed_formula.discover(pairs, reads, sends)
                self.assertEqual(bool(shared[0].formula), not change)
                self.assertEqual(bool(delta), not change)
                image = compile_runtime(fixed_updates.Updates([]), **data, expected_calls=0)
                self.assertEqual(image.code.count(b"\x60\x49"), 2 if change in ("live", "reserve") else 1)
                self.assertEqual(compile_runtime(fixed_updates.Updates([]), **data, match_code=image.code), image)
                if not change:
                    with patch.object(fixed_formula, "discover", return_value=(pairs, {})):
                        private = compile_runtime(fixed_updates.Updates([]), **data, expected_calls=0)
                    self.assertLess(len(image.code), len(private.code))
                    self.assertEqual(compile_runtime(fixed_updates.Updates([]), **data, match_code=private.code), private)
                    for i, pc in enumerate(image.body_pc):
                        trace = lift_remote.trace(image.code, pc, effects=i >= 2, mixed=i >= 2, arithmetic=True)
                        self.assertEqual(trace.count("(.calc .add "), 1)
                        self.assertEqual(trace.count("(.calc .sub "), int(i >= 2))

        # Two aliases share the first two reads and a calculation. A
        # pair of independent actions supplies two more helper sites.
        for private in (False, True):
            data = plans()
            for row in data["remotes"] + data["sends"]:
                row["following"][0]["tag"] = row["tag"]
            for row in data["sends"]:
                row["following"][-2]["tag"] = row["tag"] + int(private)
            ref = data["sends"][0]
            for j in range(2):
                name = f"other{j}"
                payment = dict(ref["following"][1], tag=0x32141234+j)
                data["sends"].append(dict(ref, name=name, reads=[0], following=[payment]))
                data["methods"][name] = (0x55883333+j, 0, False)

            def build(**kw):
                return compile_runtime(fixed_updates.Updates([]), **data, **kw)

            legacy = build(expected_calls=0)
            selected = build(expected_calls=0, borrow_targets=True)
            if private:
                # Even though the remaining four reads share a helper,
                # a private third read cannot provide the padding word.
                self.assertEqual(legacy.code.count(bytes.fromhex("5afa")), 2)
                self.assertEqual(legacy, selected)
                continue
            self.assertLess(len(selected.code), len(legacy.code))
            self.assertEqual(build(match_code=selected.code), selected)
            for i, pc in enumerate(selected.body_pc):
                trace = lift_remote.trace(selected.code, pc, effects=i >= 2, mixed=i >= 2, arithmetic=True)
                self.assertEqual(trace.count("(.direct "), (2, 2, 3, 3, 1, 1)[i])
                self.assertEqual(trace.count("(.calc .sub "), int(i == 2 or i == 3))

    def test_shared_view_action_prefix(self):
        for widths in ([1, 1], [0, 0], [0, 1, 1], [2, 0, 2]):
            n = len(widths)
            for cached in range(n + 1):
                with self.subTest(widths=widths, cached=cached):
                    plan = paired_requests(n, cached=cached, widths=widths)

                    def build(**opts):
                        return compile_runtime(fixed_updates.Updates([]), **plan, **opts)

                    with patch.object(fixed_prefix, "discover", return_value=((), {})):
                        separate = build(expected_calls=0)
                    image = build(expected_calls=0)
                    self.assertLess(len(image.code), len(separate.code))
                    self.assertEqual(image.code.count(bytes.fromhex("5afa")), n)
                    for out in (image, separate):
                        self.assertEqual(build(match_code=out.code), out)
                    for i, pc in enumerate(image.body_pc):
                        hint = lift_remote.trace(image.code, pc, effects=i >= 2, mixed=i >= 2, arithmetic=True)
                        self.assertEqual(hint.count("(.direct "), n)
                        self.assertEqual(hint.count(".move "), max(1, cached) if i >= 2 else 0)

    def test_shared_prefix_windows(self):
        # The first action uses both helpers too, but a pair of aliases
        # and two views reach the second body. Its final read can return
        # straight to either continuation with the original stack intact.
        plan = paired_requests(2)
        for row in plan["remotes"] + plan["sends"]:
            row["following"][0]["tag"] = row["tag"]
        action = plan["sends"][0]
        plan["sends"].insert(0, dict(action, name="other", following=action["following"][:-1]))
        plan["methods"]["other"] = (0x55883333, 0, False)
        calls = [fixed_sends.Send.parse(row) for row in plan["sends"]]
        reads = [fixed_remote.Read.parse(row) for row in plan["remotes"]]
        pairs, _ = fixed_prefix.discover(reads, calls)
        contexts, costs = fixed_sends.read_windows(calls, pairs, list(fixed_remote.groups(reads)), forward=True)
        self.assertEqual(contexts[(0x12345678, ("self",))].owner, (1, 0))
        self.assertEqual(costs, {"other": -62, "act0": -39, "act1": -39, "view0": -39, "view1": -39})
        payments, costs = fixed_sends.call_windows(calls, relocate=True)
        self.assertEqual(payments[1].owner, (1, 2))
        self.assertEqual(costs, {"other": -27, "act0": -43, "act1": -43})

        def build(**opts):
            return compile_runtime(fixed_updates.Updates([]), **plan, **opts)

        read, call = fixed_sends.read_windows, fixed_sends.call_windows
        with (patch.object(fixed_sends, "read_windows", lambda *args, **_: read(*args)),
              patch.object(fixed_sends, "call_windows", lambda *args, **_: call(*args))):
            archived = build(expected_calls=100)
        current = build(expected_calls=100)
        self.assertLess(len(current.code), len(archived.code))
        for out in (archived, current):
            self.assertEqual(build(match_code=out.code), out)
            self.assertEqual(out.code.count(bytes.fromhex("5afa")), 1)
            self.assertEqual(out.code.count(bytes.fromhex("5af1")), 1)
            for i, pc in enumerate(out.body_pc):
                hint = lift_remote.trace(out.code, pc, effects=i >= 2, mixed=i >= 2, arithmetic=True)
                self.assertEqual(hint.count("(.direct "), 2)
                self.assertEqual(hint.count(".move "), (0, 0, 1, 2, 2)[i])

    def test_separate_incompatible_prefixes(self):
        for change in ("tag", "args", "guard", "unused", "call"):
            with self.subTest(change=change):
                plan = paired_requests(2)
                for read in plan["remotes"]:
                    step, = read["following"]
                    if change == "tag":
                        read["tag"] += 1
                    elif change == "args":
                        read["args"] = ["sender"]
                    elif change == "guard":
                        read["following"] = [step | dict(before=[])]
                    elif change == "unused":
                        read.update(after=[], result=["temp", 1])
                if change == "call":
                    for send in plan["sends"]:
                        send["reads"] = [0, 2]
                reads = [fixed_remote.Read.parse(r) for r in plan["remotes"]]
                sends = [fixed_sends.Send.parse(r) for r in plan["sends"]]
                self.assertEqual(fixed_prefix.discover(reads, sends), ((), {}))

    def test_last_use(self):
        for name, tests, outputs, saved, _ in arithmetic_cases():
            with self.subTest(case=name):
                with without_last_use():
                    old = arithmetic_path(tests, outputs)
                new = arithmetic_path(tests, outputs)
                self.assertEqual(len(old.code) - len(new.code), saved)
                for image in (old, new):
                    self.assertEqual(arithmetic_path(tests, outputs, match_code=image.code), image)
                    hint = lift_remote.trace(image.code, image.body_pc[0], effects=True, mixed=True,
                                             arithmetic=True)
                    self.assertEqual(hint.count("(.direct "), 1)
                    self.assertEqual(hint.count(".move "), 1)

    def test_last_use_window(self):
        with without_last_use():
            old = deep_path(13)
            with self.assertRaisesRegex(ValueError, "outside EVM DUP window"):
                deep_path(14)
        self.assertEqual(deep_path(13, match_code=old.code), old)
        for image, index in ((old, 16), (deep_path(13), 15), (deep_path(14), 16)):
            hint = lift_remote.trace(image.code, image.body_pc[0], effects=True, mixed=True, arithmetic=True)
            self.assertIn(f"(.dup {index})", hint)
        with self.assertRaisesRegex(ValueError, "outside EVM DUP window"):
            deep_path(15)

    def test_shared_mixed_body(self):
        methods = {"north": (0x11223344, 1, False), "south": (0x11223345, 1, False)}

        def build(count=6, **kw):
            rows = [twin("north", 0, 1, count=count), twin("south", 1, 0, count=count)]
            return compile_runtime(fixed_updates.Updates([]), methods=methods, sends=rows, **kw)

        groups, emit = fixed_sends._groups, fixed_sends.emit
        with patch.object(fixed_sends, "emit", side_effect=lambda *args, **kw:
                          emit(*args, **(kw | dict(live_targets=False)))):
            archived = build()
            # Reproduce the old byte image before either kind of sharing.
            with (patch.object(fixed_sends, "_groups", lambda calls, **_: groups(calls, share_mixed=False)),
                  patch.object(fixed_sends, "read_windows", return_value=({}, {}))):
                prior = build()
        self.assertEqual(sha256(prior.code).hexdigest(),
                         "b95432ac9b105ab77aedbe40a1f1dd4688fea20837e8a9e463560708d5e061dc")
        with without_last_use():
            cached = build()
        out = build()
        self.assertLess(len(archived.code), len(prior.code))
        self.assertEqual(len(archived.code) - len(cached.code), 2)
        self.assertEqual(len(cached.code) - len(out.code), 6)
        self.assertEqual(out.code.count(bytes.fromhex("f01bae99")), 1)
        for image in (prior, archived, cached, out):
            self.assertEqual(build(match_code=image.code), image)
            for pc in image.body_pc:
                hint = lift_remote.trace(image.code, pc, effects=True, mixed=True, arithmetic=True)
                self.assertEqual(hint.count(".invoke "), 3)
                self.assertEqual(hint.count(".move "), 2)
                self.assertEqual(hint.count(".calc "), 6)
                self.assertEqual(hint.count("(.next .load)"), 5 if image is prior else 2)
                if image is archived:
                    self.assertIn("(.dup 16)", hint)
                elif image is cached:
                    self.assertIn("(.dup 13) (.move .direct", hint)
                    self.assertNotIn("(.dup 16)", hint)
                elif image is out:
                    self.assertIn("(.dup 7) (.move .direct", hint)
                    self.assertNotIn("(.dup 16)", hint)
        # One more arithmetic result would require DUP17. Keep separate paths.
        self.assertEqual(build(7).code.count(bytes.fromhex("f01bae99")), 2)
        with self.assertRaisesRegex(ValueError, "runtime.hex"):
            build(match_code=out.code.replace(bytes.fromhex("f01bae99"), bytes.fromhex("f01bae98")))

    def test_mixed_target_budget(self):
        # One unshared path. With one free word keep the address used
        # three times rather than the one used twice. With none, reload.
        for count, loads in ((6, 2), (7, 2), (8, 3), (9, 5), (10, 5)):
            row = twin("batch", 0, 1, count=count)
            out = compile_runtime(fixed_updates.Updates([]), methods={"batch": (0x11223344, 1, False)},
                                  sends=[row])
            hint = lift_remote.trace(out.code, out.body_pc[0], effects=True, mixed=True, arithmetic=True)
            self.assertEqual(hint.count("(.next .load)"), loads)
            self.assertEqual(hint.count(".calc "), count)
            self.assertEqual(hint.count(".invoke "), 3)
            self.assertEqual(hint.count(".move "), 2)

    def test_mixed_slot_aliases(self):
        def compile_rows(pair):
            methods = {row["name"]: (0x11223344 + i, 1, False) for i, row in enumerate(pair)}
            return compile_runtime(fixed_updates.Updates([]), methods=methods, sends=pair)

        pair = [twin("north", 0, 1), twin("south", 1, 0)]
        # The second target is read as a storage key by an intermediate
        # arithmetic step. Preserve that key while caching the first target.
        for i, row in enumerate(pair):
            row["following"][-1]["before"][0][2] = ["slot", 1-i]
        out = compile_rows(pair)
        self.assertEqual(out.code.count(bytes.fromhex("f01bae99")), 1)
        for pc in out.body_pc:
            hint = lift_remote.trace(out.code, pc, effects=True, mixed=True, arithmetic=True)
            self.assertEqual(hint.count("(.next .load)"), 4)
        for changed in (["slot", 1], ["lit", 0]):
            pair[1]["following"][-1]["before"][0][2] = changed
            self.assertEqual(compile_rows(pair).code.count(bytes.fromhex("f01bae99")), 2)
        # A different read/send split also prohibits sharing.
        pair[1] = twin("south", 1, 0)
        pair[0] = twin("north", 0, 1) | dict(reads=[0, 2, 3])
        self.assertEqual(compile_rows(pair).code.count(bytes.fromhex("f01bae99")), 2)

    def test_checked_scale(self):
        arg = ["arg", 0]
        short = bytes.fromhex("81810291820418")

        with patch.object(fixed_updates, "_scale", return_value=None):
            archived = scale_image(arg, ["lit", 997])
        self.assertEqual(scale_image(arg, ["lit", 997], archived.code), archived)
        self.assertEqual(len(archived.code) - len(scale_image(arg, ["lit", 997]).code), 5)
        for n in (1, 17, 997, 2**256 - 1):
            lit = ["lit", n]
            out = scale_image(arg, lit)
            self.assertEqual(out, scale_image(lit, arg))
            self.assertIn(short, out.code)
            self.assertIn("(.mul ", lift_remote.trace(out.code, out.body_pc[0], effects=True,
                                                      mixed=True, arithmetic=True))
            with self.assertRaisesRegex(ValueError, "runtime.hex"):
                scale_image(arg, lit, out.code.replace(short, short[:-1] + b"\x14"))
        for other in (["lit", 0], arg, ["slot", 0]):
            out = scale_image(arg, other)
            self.assertNotIn(short, out.code)
            self.assertIn(".calc .mul ", lift_remote.trace(out.code, out.body_pc[0], effects=True,
                                                           mixed=True, arithmetic=True))
        code, = fixed_updates.requirements([["mul", ["temp", 0], ["lit", 17]]], "fail", 16)
        self.assertTrue(code.startswith("DUP16 17 SWAP1 "))

    def test_nonzero_divisor(self):
        arg, zero, k = ["arg", 0], ["lit", 0], ["lit", 9]
        first, second, x, y = (["temp", i] for i in range(4))

        def build(denominator, guard=True, match=None):
            # The same peer may return zero on the second read. An earlier
            # positive reply stays valid only under its own binding.
            ask = dict(target=0, tag=0x12345678, args=["self"])
            tests = [["mul", first, k], ["add", second, x], ["div", arg, denominator]]
            send = dict(target=0, tag=0x76543210, before=tests, args=["sender", "temp4"])
            row = dict(ask, name="ratio", types=["uint256"], reads=[0, 1], writes=[],
                       following=[dict(ask, before=[["lt", zero, first]] if guard else []), send])
            return compile_runtime(fixed_updates.Updates([]), methods={"ratio": (0x11335577, 1, False)},
                                   sends=[row], match_code=match)

        for divisor, guard, direct in ((first, True, True), (second, True, False), (x, True, True),
                                       (y, True, True), (y, False, False), (zero, True, False),
                                       (arg, True, False), (k, False, True)):
            image = build(divisor, guard)
            hint = lift_remote.trace(image.code, image.body_pc[0], effects=True, mixed=True, arithmetic=True)
            self.assertEqual(".calc .div " in hint, not direct)
            self.assertEqual(hint.count("(.binary .div)"), 1 + int(direct))  # also the MUL witness
        emit = fixed_sends.emit
        with patch.object(fixed_sends, "emit", side_effect=lambda *args, **kw:
                          emit(*args, **(kw | dict(live_targets=False)))):
            archived = build(y)
        self.assertEqual(build(y, match=archived.code), archived)
        with patch.object(fixed_sends, "emit", side_effect=lambda *args, **kw:
                          emit(*args, **(kw | dict(last_use=False)))):
            cached = build(y)
        self.assertEqual(build(y, match=cached.code), cached)
        self.assertEqual(len(archived.code) - len(cached.code), 2)
        self.assertEqual(len(cached.code) - len(build(y).code), 2)
        for scale in (True, False):
            with patch.object(fixed_sends, "emit", side_effect=lambda *args, **kw:
                              emit(*args, **(kw | dict(scale=scale, simplify_div=False, live_targets=False)))):
                prior = build(y)
            self.assertEqual(build(y, match=prior.code), prior)
            self.assertEqual(len(prior.code) - len(archived.code), 7 if scale else 12)

    def test_checked_cache_across_calls(self):
        row = checked_request()
        kw = dict(methods={"redeem": (0x11335577, 1, False)}, sends=[row])
        arg, val = ["arg", 0], ["slot", 3]
        local = fixed_updates.Updates([])
        call = fixed_sends.Send.parse(row)
        self.assertEqual(fixed_sends._cache(call, 1, True), {tuple(val)})
        self.assertEqual(fixed_sends._cache(call, 2, True), {tuple(val), tuple(arg)})
        old_emit = fixed_sends.emit
        with patch.object(fixed_sends, "emit", side_effect=lambda *args, **kw:
                          old_emit(*args, **(kw | {"reuse": False, "compact": False}))):
            old = compile_runtime(local, **kw)
        new = compile_runtime(local, **kw)
        self.assertEqual(sha256(old.code).hexdigest(),
                         "541af11c1aa872b9bfb896476ae81060ee4e0c58bb516989d96b48b8f20cf72a")
        self.assertEqual(len(old.code) - len(new.code), 7)
        load = bytes.fromhex("600435")
        for image, count in ((old, 3), (new, 1)):
            self.assertEqual(image.code.count(load), count)
            trace = lift_remote.trace(image.code, image.body_pc[0], effects=True, mixed=True, arithmetic=True)
            self.assertEqual(trace.count(".calc "), 3)
            self.assertIn(".done", trace)
            self.assertEqual(compile_runtime(local, **kw, match_code=image.code), image)
            with self.assertRaisesRegex(ValueError, "runtime.hex"):
                compile_runtime(local, **kw, match_code=image.code.replace(load, bytes.fromhex("602435")))

        # The second call keeps the first argument word in memory. One
        # arithmetic use and one effective argument load do not justify caching.
        twice = row | dict(before=row["before"][:1], args=["arg0"], following=[
            dict(target=1, tag=0x98765432, args=["arg0"])],
            effect=dict(tests=[], writes=[[3, ["temp", 0]]], logs=[]))
        self.assertFalse(fixed_sends._cache(fixed_sends.Send.parse(twice), 2, True))

    def test_msize_across_calls(self):
        out = variable_width()
        hint = lift_remote.trace(out.code, out.body_pc[0], effects=True, mixed=True)
        self.assertEqual(hint.count(".msize "), 4)
        self.assertEqual(hint.count(".move "), 3)
        self.assertIn("(.dup 5) (.direct 20 (.op (.next .zero) (.mload ", hint)
        self.assertEqual(hint.count("(.next .load)"), 1)
        self.assertEqual([hint.count(f".word {i} ") for i in range(5)], [4, 2, 2, 2, 1])
        with without_mixed_inlining():
            archived = variable_width()
        self.assertEqual(sha256(archived.code).hexdigest(),
                         "2a54cee0bb0e660c3f9078a83215f33b37247941641b11e8ae9186d17df4499e")
        self.assertEqual(len(archived.code) - len(out.code), 8)
        self.assertLess(fixed_dispatch.deployment(out.code, None), fixed_dispatch.deployment(archived.code, None))
        self.assertEqual(hint.count("(.direct "), 1)
        self.assertEqual(lift_remote.trace(archived.code, archived.body_pc[0], effects=True,
                                           mixed=True).count("(.invoke "), 1)
        for image in (out, archived):
            self.assertEqual(variable_width(match_code=image.code), image)

    def test_mixed_read_guard(self):
        out = variable_width()
        marker = bytes.fromhex("5afa3d6020141615601457")
        self.assertIn(marker + bytes.fromhex("5f51"), out.code)
        for i in range(1, len(marker)):
            with self.subTest(offset=i):
                altered = bytearray(out.code)
                altered[out.code.index(marker) + i] ^= 1
                self.assertRaises(ValueError, lift_remote.trace, altered, out.body_pc[0], effects=True, mixed=True)
                with self.assertRaisesRegex(ValueError, "runtime.hex"):
                    variable_width(match_code=bytes(altered))
        short = out.code.replace(marker, marker.replace(b"\x60\x20", b"\x59"))
        with self.assertRaisesRegex(ValueError, "expected explicit word size"):
            lift_remote.trace(short, out.body_pc[0], effects=True, mixed=True)

    def test_profiled_mixed_reads(self):
        for counts, savings in (((3,), [100]), ((1, 2), [26, 74]), ((3, 3, 1), [100, 100, 37])):
            def build(**kw):
                return mixed_image(counts, **kw)

            shared = build()
            direct = build(expected_calls=10_000)
            self.assertEqual(build(expected_calls=0), shared)
            self.assertEqual(build(call_weights={"0xffffffff": 10_000}), shared)
            delta = fixed_dispatch.deployment(direct.code, None) - fixed_dispatch.deployment(shared.code, None)
            self.assertGreater(delta, 0)
            self.assertGreater(len(direct.code), len(shared.code))
            for image, kind in ((shared, "invoke"), (direct, "direct")):
                self.assertEqual(build(match_code=image.code), image)
                for pc, count in zip(image.body_pc, counts):
                    hint = lift_remote.trace(image.code, pc, effects=True, mixed=True)
                    self.assertEqual(hint.count(f"(.{kind} "), count)
                    self.assertEqual(hint.count("(.move "), 1)
            # Uniform workloads do not reorder the dispatcher. On a single
            # method the precise same threshold also applies to a named weight.
            limit = (delta * len(counts) + sum(savings) - 1) // sum(savings)
            self.assertEqual(build(expected_calls=limit-1), shared)
            self.assertEqual(build(expected_calls=limit), direct)
            if len(counts) == 1:
                self.assertEqual(build(call_weights={"swap0": limit-1}), shared)
                self.assertEqual(build(call_weights={"swap0": limit}), direct)

    def test_strict_call_layout(self):
        for count in (1, 2, 3, 16):
            for slots, sizes in ((1, 1), (2, 1), (1, 2), (2, 2)):
                for separate in (False, True):
                    with self.subTest(count=count, slots=slots, sizes=sizes, separate=separate):
                        out = send_image(count, slots, sizes, separate=separate)
                        with patch.object(fixed_sends, "_windows", return_value=(False, False, False)):
                            direct = send_image(count, slots, sizes, separate=separate)
                        if count == 1:
                            self.assertEqual(out, direct)
                        else:
                            self.assertLess(len(out.code), len(direct.code))
                        self.assertEqual(out.code.count(bytes.fromhex("5af15f51600114")), 1)
                        for pc in out.body_pc:
                            hint = lift_remote.trace(out.code, pc, effects=True, mixed=True)
                            self.assertEqual(hint.count(".move .direct "), 1 if separate else count)
                            self.assertEqual(hint.count("(.word 1 "), 1)
                            self.assertIn(".done", hint)

    def test_batch_targets(self):
        # Different selectors, slots and arities between methods. Within
        # each method every call is acknowledged independently.
        first = dict(target=2, tag=0x12345678, args=["arg0"])
        second = dict(target=4, tag=0x25263373, args=["arg0", "arg1"])
        rows = [dict(step, types=["address", "address"], writes=[], name=f"call{i}",
                     following=[dict(step, args=["arg1", *step["args"][1:]])])
                for i, step in enumerate((first, second))]
        methods = {r["name"]: (0x03450678 + i, 2, False) for i, r in enumerate(rows)}

        def build(**kw):
            return compile_runtime(fixed_updates.Updates([]), methods=methods, sends=rows, **kw)

        for options in ({}, dict(expected_calls=10000)):
            with patch.object(fixed_sends, "repeated", return_value=False):
                previous = build(**options)
            cached = build(**options)
            self.assertLess(len(cached.code), len(previous.code))
            for image, loads in ((previous, 2), (cached, 1)):
                self.assertEqual(build(match_code=image.code), image)
                for pc in image.body_pc:
                    trace = lift_remote.trace(image.code, pc, effects=True, mixed=True)
                    self.assertEqual(trace.count(".move .direct "), 2)
                    self.assertEqual(trace.count(".next .load"), loads)
                    self.assertEqual(trace.count(".shr "), 2)
                    if image == cached:
                        self.assertEqual(trace.count(".next .input"), 2)
            guard = bytes.fromhex("8060a01c")
            self.assertIn(guard, cached.code)
            with self.assertRaisesRegex(ValueError, "runtime.hex"):
                build(match_code=cached.code.replace(guard, bytes.fromhex("8060a11c"), 1))

        for changes in (dict(reads=[0]), dict(following=[]), dict(target=7), dict(tag=3),
                        dict(before=[["lt", ["lit", 0], ["arg", 0]]])):
            self.assertFalse(fixed_sends.repeated([fixed_sends.Send.parse(rows[0] | changes)]))

    def test_batch_amortization(self):
        # A one-byte selector and a cheap commit make retaining the words
        # cost extra bytes. Only a sufficiently busy profile should buy them.
        step = dict(target=2, tag=5, args=["arg0"])
        row = dict(step, name="write", types=["uint256"], writes=[[4, "arg0"]], following=[step])

        def build(**opts):
            return compile_runtime(fixed_updates.Updates([]), methods={"write": (0xabcabcab, 1, False)},
                                   sends=[row], **opts)

        previous, cached = build(), build(expected_calls=20)
        self.assertGreater(len(cached.code), len(previous.code))
        self.assertEqual(previous, build(call_weights={"0xffffffff": 1000}))
        self.assertEqual(cached, build(match_code=cached.code))
        cost = fixed_dispatch.deployment(cached.code, None) - fixed_dispatch.deployment(previous.code, None)
        saved = fixed_sends.batch_savings([fixed_sends.Send.parse(row)], inline=False)["write"]
        threshold = (cost + saved - 1) // saved
        self.assertEqual(previous, build(expected_calls=threshold-1))
        self.assertEqual(cached, build(expected_calls=threshold))

    def test_profiled_call_layouts(self):
        for separate in (False, True):
            for slots, sizes in ((1, 1), (2, 1), (1, 2), (2, 2)):
                def build(**kwargs):
                    return send_image(2, slots, sizes, separate=separate, **kwargs)

                shared = build()
                self.assertEqual(shared, build(expected_calls=0))
                self.assertEqual(shared, build(call_weights={"0xffffffff": 9000}))
                flat = build(call_weights={"call0": 9000})
                self.assertEqual(flat.code.count(bytes.fromhex("5af15f51600114")), 2)
                self.assertGreater(len(flat.code), len(shared.code))
                for out in (shared, flat):
                    self.assertEqual(build(match_code=out.code), out)
                    for pc in out.body_pc:
                        hint = lift_remote.trace(out.code, pc, effects=True, mixed=True)
                        self.assertEqual(hint.count(".move .direct "), 1 if separate else 2)
                mutation = flat.code.replace(bytes.fromhex("5af15f51"), bytes.fromhex("5af15f50"), 1)
                with self.assertRaisesRegex(ValueError, "runtime.hex"):
                    build(match_code=mutation)

    def test_shared_call_continuations(self):
        # A storage writer, two unchanged actions, four acknowledgements.
        # Only the last CALL in an unchanged action may skip to release.
        rows = [dict(name=f"mode{i}", target=i % 2, tag=0xAABB0000+i, args=["sender"],
                     types=[], writes=[]) for i in range(3)]
        rows[0]["writes"] = [[7, "sender"]]
        rows[1]["following"] = [dict(target=2, tag=0x12345678, args=["self", "sender"])]
        methods = {s["name"]: (0x33441510+i, 0, False) for i, s in enumerate(rows)}

        def build(**options):
            return compile_runtime(fixed_updates.Updates([]), methods=methods, sends=rows, **options)

        with patch.object(fixed_sends, "release_options", return_value=[]):
            archived = build()
        shared = build()
        attached = build(expected_calls=100)
        self.assertLess(len(shared.code), len(archived.code))
        self.assertLess(len(attached.code), len(shared.code))
        self.assertEqual(attached.code.count(lift.RELEASE), 1)
        self.assertEqual(shared.code.count(lift.RELEASE), 2)
        for out in (archived, shared, attached):
            self.assertEqual(build(match_code=out.code), out)
            self.assertEqual(out.code.count(lift.ACQUIRE), 3)
            for i, pc in enumerate(out.body_pc):
                hint = lift_remote.trace(out.code, pc, effects=True, mixed=True)
                self.assertEqual(hint.count(".move .direct "), 2 if i == 1 else 1)
                self.assertEqual(hint.count(".op .store "), int(i == 0))
                self.assertIn(".done", hint)
        # Altering the common exit cannot replay under the archive fallback.
        broken = attached.code.replace(lift.RELEASE, b"\0" * len(lift.RELEASE))
        with self.assertRaisesRegex(ValueError, "runtime.hex"):
            build(match_code=broken)

    def test_release_cutoff(self):
        # One early shared helper costs 5 + 3*n. Inline releases cost
        # 4*n - 1 if the last trace reaches the end of the code.
        for n in range(1, 8):
            with self.subTest(actions=n):
                unchanged = send_image(n, 1, 1, separate=True)
                self.assertEqual(unchanged.code.count(lift.RELEASE[:-1]), 1)
                for pc in unchanged.body_pc:
                    self.assertIn(".done", lift_remote.trace(unchanged.code, pc, effects=True, mixed=True))
                common = send_image(n, 1, 1, separate=True, record=True)
                self.assertEqual(common.code.count(lift.RELEASE[:-1]), 1)
                for pc in common.body_pc:
                    trace = lift_remote.trace(common.code, pc, effects=True, mixed=True)
                    self.assertEqual(trace.count(".op .store "), 1)
                    self.assertIn(".done", trace)
                # Distinct destinations require distinct writes even if the
                # release itself can be shared above the size cutoff.
                out = send_image(n, 1, 1, separate=True, record=True, distinct=True)
                if n > 1:
                    self.assertLess(len(common.code), len(out.code))
                inline = n <= 6
                self.assertEqual(out.code.count(lift.RELEASE), n - 1 if inline else 1)
                self.assertEqual(out.code.endswith(lift.RELEASE[:-1]), inline)
                for pc in out.body_pc:
                    trace = lift_remote.trace(out.code, pc, effects=True, mixed=True)
                    self.assertEqual(trace.count(".op .store "), 1)
                    self.assertIn(".done", trace)

    def test_reply_cutoff(self):
        reply = bytes.fromhex("5f52595ff3")
        for n in (1, 2, 3, 4):
            with self.subTest(getters=n):
                names = [f"value{i}" for i in range(n)]
                getters = fixed.Getters.parse([[k, i, "uint256", None] for i, k in enumerate(names)])
                methods = {k: (0x11223344+i, 0, True) for i, k in enumerate(names)}
                methods["sync"] = METHODS["sync"]
                out = compile_runtime(fixed_updates.Updates([]), methods=methods,
                                      getters=getters, remotes=[SYNC])
                self.assertEqual(out.code.count(reply), n if n <= 3 else 1)
                for pc in out.body_pc[:n]:
                    self.assertIn(".word", lift.trace(out.code, pc))
                self.assertTrue(out.code.endswith(lift.RELEASE[:-1]))

    def test_local_compatibility(self):
        kw = dict(getters=GETTERS, methods=LOCAL_METHODS, order=["configure", "cached"])
        out = compile_runtime(LOCAL, **kw)
        self.assertEqual(out, compile_runtime(LOCAL, **kw, remotes=[]))
        self.assertEqual(out.remote_indices, ())
        # Two local methods use the same linear dispatcher with or without remote plans.
        old = bytes.fromhex(
            "5f5c601e575f3560e01c80633344556614602f57806321222324146022575b5f5ffd"
            "5b5034601e575f545f52595ff35b50346024361017601e5760015f5d6004356003555f5f5d00")
        self.assertEqual(sha256(old).hexdigest(),
                         "55b3118c60c5f1f24b8bd527274cc08675b68df824169c64756128ba5531004d")
        self.assertEqual(compile_runtime(LOCAL, **kw, match_code=old).code, old)
        self.assertEqual(compile_runtime(LOCAL, **kw, match_code=out.code), out)
        body = bytes.fromhex("60043560035500")
        probed = old[:out.body_pc[0]] + lift.LOCAL + body
        self.assertEqual(compile_runtime(LOCAL, **kw, match_code=probed).code, probed)
        self.assertEqual(out.code, old[:out.body_pc[0]] + body)
        for bad in (old[:-1], out.code[:-1], old[:-4] + b"\x00", out.code[:-1] + lift.RELEASE):
            with self.subTest(image=bad), self.assertRaisesRegex(ValueError, "runtime.hex"):
                compile_runtime(LOCAL, **kw, match_code=bad)

    def test_mixed_legacy_layout(self):
        # Outside the optional dispatch search, ten local updates and one
        # remote sync used to jump to a shared release. Pin the 95521292
        # image and exercise relocation of all arms on archive replay.
        rows = [dict(LOCAL.rows["configure"], name=f"edit{i}", selector=0x11223344+i)
                for i in range(10)]
        methods = {r["name"]: (r["selector"], 1, False) for r in rows}
        methods["sync"] = METHODS["sync"]
        updates = fixed_updates.Updates(rows)
        kw = dict(methods=methods, remotes=[SYNC])
        body = fixed_update_image._body
        with patch.object(fixed_update_image, "_body",
                          side_effect=lambda *args, **kw: body(*args, lock_local=True)):
            old = compile_runtime(updates, **kw)
        self.assertEqual(sha256(old.code).hexdigest(),
                         "873bf4cee36e6c8f123f596bdbd6b6a63c28922c0af0303b31a01aafad3dd438")
        self.assertEqual(compile_runtime(updates, **kw, match_code=old.code), old)
        out = compile_runtime(updates, **kw)
        self.assertNotIn(lift.RELEASE, out.code)
        self.assertTrue(out.code.endswith(lift.RELEASE[:-1]))
        for pc, old_pc in zip(out.body_pc[:-1], old.body_pc[:-1]):
            self.assertTrue(out.code.startswith(bytes.fromhex("60043560035500"), pc))
            self.assertIn(".done", lift.guarded(out.code, pc))
            self.assertIn(".done", lift.guarded(old.code, old_pc))
        for image in (out, old):
            pc = image.body_pc[-1]
            self.assertTrue(image.code.startswith(lift.ACQUIRE, pc))
            self.assertIn(".done", lift_remote.trace(image.code, pc, effects=True))

    def test_paired_transient_exits(self):
        # Width checks precede the TSTORE. Plain and event exits must agree
        # with the entry, even when a later arm contains the other exit.
        width = bytes.fromhex("60043560a01c601457")
        for body in (bytes.fromhex("5f5f55"), bytes.fromhex("5f5f5fa1")):
            guarded = width + lift.ACQUIRE + body
            local = width + lift.LOCAL + body
            self.assertEqual(lift.guarded(guarded + lift.RELEASE, 0),
                             lift.guarded(local + lift.STOP, 0))
            self.assertEqual(lift.guarded(width + body + lift.STOP, 0),
                             lift.guarded(local + lift.STOP, 0))
            for invalid in (guarded + lift.STOP, local + lift.RELEASE, local, guarded):
                with self.subTest(image=invalid), self.assertRaises(ValueError):
                    lift.guarded(invalid, 0)
        for prefix in ("", "605550", "61a05550", "5f5f52", "5f5ffd", "5f5f575f5f55"):
            with self.subTest(prefix=prefix), self.assertRaisesRegex(ValueError, "direct write"):
                lift.guarded(width + bytes.fromhex(prefix) + lift.STOP, 0)

    def test_pure_read_layouts(self):
        def build(count, *, args=("self",), **kwargs):
            reads = [dict(FUNDS, name=f"g{i}", args=list(args)) for i in range(count)]
            methods = {row["name"]: (i+5, 0, True) for i, row in enumerate(reads)}
            return compile_runtime(fixed_updates.Updates([]), methods=methods, remotes=reads, **kwargs)

        # An existing two-reader image must still verify from its bytes alone.
        old = bytes.fromhex(
            "5f5c601e575f3560e01c80630000000514603b5780630000000614605b575b5f5ffd5b5f5260205ff3"
            "5b5afa15601e573d602018601e575f519056"
            "5b5034601e576370a082315f5230602052602260205f6024601c600354602956"
            "5b5034601e576370a082315f5230602052602260205f6024601c600354602956")
        self.assertEqual(len(old)-len(build(2).code), 7)
        archived = build(2, match_code=old)
        self.assertEqual(archived.code, old)
        self.assertIn(".invoke ", lift_remote.trace(old, archived.body_pc[0]))

        # Three one-argument reads cost five extra bytes to inline. Twenty-four
        # completed reads amortize that cost. A selector miss saves no body gas.
        for n, args, options, direct in (
                (2, ("self",), {}, True), (3, (), {}, True), (3, ("self",), {}, False),
                (3, ("self",), dict(expected_calls=23), False),
                (3, ("self",), dict(call_weights={"g1": 24}), True),
                (3, ("self",), dict(call_weights={"g1": 23, "0x00000000": 1}), False),
                (4, ("self",), dict(expected_calls=23), False),
                (4, ("self",), dict(call_weights={"g1": 300}), True)):
            with self.subTest(count=n, args=args, options=options):
                out = build(n, args=args, **options)
                for pc in out.body_pc:
                    self.assertIn(".direct " if direct else ".invoke ", lift_remote.trace(out.code, pc))
                self.assertEqual(build(n, args=args, match_code=out.code), out)
                changed = out.code.replace(bytes.fromhex("5afa"), bytes.fromhex("5af1"), 1)
                self.assertNotEqual(changed, out.code)
                with self.assertRaisesRegex(ValueError, "runtime.hex"):
                    build(n, args=args, match_code=changed)

    def test_single_reader(self):
        methods = {k: (METHODS | LOCAL_METHODS)[k] for k in ("sync", "cached")}
        out = compile_runtime(fixed_updates.Updates([]), methods=methods, getters=GETTERS,
                              order=list(methods), remotes=[SYNC])
        action, getter = out.body_pc
        self.assertIn(bytes.fromhex("6005545afa"), out.code[action:])  # SLOAD, GAS, STATICCALL
        self.assertTrue(out.code.endswith(bytes.fromhex("5f515f555f5f5d")))  # load, store, release, implicit STOP
        self.assertNotIn(bytes.fromhex("90565b"), out.code)  # no SWAP1 JUMP JUMPDEST
        self.assertIn(".direct", lift_remote.trace(out.code, action, effects=True))
        self.assertTrue(out.code.startswith(bytes.fromhex("5f545f52595ff3"), getter))
        self.assertIn(".store", lift_remote.trace(out.code, action, effects=True))

    def test_mixed_order(self):
        methods = LOCAL_METHODS | METHODS
        order = ["sync", "configure", "funds", "cached"]
        out = compile_runtime(LOCAL, getters=GETTERS, methods=methods, order=order,
                              remotes=[FUNDS, SYNC])
        self.assertEqual(out.remote_indices, (0, 2))
        self.assertEqual(out.action_indices, (1,))
        self.assertEqual([a[0] for a in out.arms], [methods[k][0] for k in order])
        self.assertEqual([a[3] for a in out.arms], [4, 36, 4, 4])
        code = out.code
        self.assertTrue(code.startswith(bytes.fromhex("5f5c603157")))  # guard before dispatch
        self.assertTrue(code.startswith(lift.REJECT, 49))
        self.assertEqual(code.count(read_helper(49)), 1)
        action, local, view, getter = out.body_pc
        self.assertTrue(code.startswith(bytes.fromhex("60043560035500"), local))
        self.assertIn(".done", lift.guarded(code, local, arithmetic=True))
        self.assertRaises(ValueError, lift_remote.trace, code, local, effects=True)
        self.assertIn(".word", lift.trace(code, getter))
        self.assertTrue(code.startswith(lift.ACQUIRE + bytes.fromhex("6318160ddd5f52"), action))
        self.assertTrue(code.startswith(bytes.fromhex("6370a082315f52305952"), view))
        self.assertIn(bytes.fromhex("60205f6004601c600554"), code[action:])
        self.assertIn(bytes.fromhex("60205f6024601c600354"), code[view:action])
        read = lift_remote.trace(code, view)
        write = lift_remote.trace(code, action, effects=True)
        for hint in (read, write):
            self.assertEqual(hint.count(".invoke 49 "), 1)
        self.assertIn(".self ", read)
        self.assertIn(".reply", read)
        self.assertNotIn(".store", read)
        self.assertIn(".store", write)
        self.assertIn(".done", write)
        self.assertNotIn(".self ", write)
        self.assertRaises(ValueError, lift_remote.trace, code, action)
        self.assertRaises(ValueError, lift_remote.trace, code, view, effects=True)

    def test_limits_and_relocation(self):
        top = 2**256 - 1
        read = FUNDS | dict(target=0, tag=0, args=["sender", "self"])
        write = SYNC | dict(tag=2**32-1, target=top-1, output=top)
        for row in (read, write):
            out = remote_only([row], {row["name"]: METHODS[row["name"]]})
            self.assertEqual(out.action_indices, ())
            self.assertEqual(out.remote_indices, (0,))
            hint = lift_remote.trace(out.code, out.body_pc[0], effects=row["output"] is not None)
            if row is read:
                self.assertIn(".reply", hint)
                self.assertLess(hint.index(".caller"), hint.index(".self"))
                self.assertIn(bytes.fromhex("5f5f52335952305952"), out.code)
                self.assertIn(bytes.fromhex("60205f6044601c5f54"), out.code)
            else:
                self.assertIn(f".push 32 {top-1}", hint)
                self.assertIn(f".push 32 {top}", hint)
                self.assertIn(".done", hint)

        # Force PUSH2 references to the common helper and each continuation.
        rows = [write | dict(name=f"r{i}") for i in range(15)]
        out = remote_only(rows, {r["name"]: (0x10000001+i, 0, False) for i, r in enumerate(rows)})
        self.assertGreater(out.code.index(read_helper(56)), 255)
        self.assertEqual(out.code.count(read_helper(56)), 1)
        for pc in out.body_pc:
            hint = lift_remote.trace(out.code, pc, effects=True)
            self.assertIn(f".go {out.code.index(read_helper(56))}", hint)
            self.assertIn(".done", hint)

    def test_inline_mutations(self):
        for row in (SYNC, FUNDS, FUNDS | dict(args=[])):
            out = remote_only([row], {row["name"]: METHODS[row["name"]]})
            pc = out.code.index(bytes.fromhex("5afa3d"))
            effects = row["output"] is not None
            hint = lift_remote.trace(out.code, out.body_pc[0], effects=effects)
            self.assertIn(".direct ", hint)
            if not effects:
                self.assertNotIn(".mload", hint)
            short = not row["args"]
            self.assertIn(f" {str(short).lower()} ", hint)
            self.assertEqual(hint.count(".msize"), (1 + int(not effects)) if short else len(row["args"]))
            for offset in range(1, 10 if short else 11):
                changed = bytearray(out.code)
                changed[pc + offset] ^= 1
                with self.subTest(offset=offset, method=row["name"]):
                    self.assertRaises(ValueError, lift_remote.trace, changed, out.body_pc[0], effects=effects)

    def test_mutations(self):
        out = remote_only([FUNDS, SYNC])
        code = out.code
        view, action = out.body_pc
        self.assertEqual(code[3], 30)
        helper = code.index(bytes.fromhex("5b5afa15601e573d602018601e575f519056"))
        for offset in (1, 2, 3, 5, 7, 9, 10, 12, 15, 16, 17):
            changed = bytearray(code)
            changed[helper + offset] ^= 1
            self.assertRaises(ValueError, lift_remote.trace, changed, view)
            self.assertRaises(ValueError, lift_remote.trace, changed, action, effects=True)
        for pos, start, effects in ((code.index(bytes.fromhex("601c600354"), view)+1, view, False),
                                    (action+1, action, True),
                                    (code.index(lift.RELEASE)+2, action, True)):
            changed = bytearray(code)
            changed[pos] ^= 1
            self.assertRaises(ValueError, lift_remote.trace, changed, start, effects=effects)
        # These are well-formed paths. The regenerated hints must change so
        # independent replay can compare the changed request with its DSL.
        for pos in (view+1, code.index(b"\x30", view), code.index(b"\x60\x03\x54", view)+1):
            changed = bytearray(code)
            changed[pos] ^= 3
            self.assertNotEqual(lift_remote.trace(changed, view), lift_remote.trace(code, view))

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 to exercise real CREATE")
    def test_anvil(self):
        sys.path.insert(0, str(ROOT / "experiment/erc20"))
        import chain
        from scenario import word
        from backend.constructor import creation

        reads = [FUNDS | dict(tag=0xdd62ed3e, args=["self", "sender"]), SYNC]
        with chain.anvil() as rpc:
            base = {"from": rpc.call("eth_accounts")[0], "gas": hex(1_000_000)}

            def deploy(rt, slots=()):
                tx = dict(base, data="0x" + creation(rt, [], slots).hex())
                receipt = rpc.send(tx)
                self.assertEqual(receipt["status"], "0x1")
                return receipt["contractAddress"]

            # Check the four possible CALL windows using two actual callees.
            peers = [deploy(bytes.fromhex("60015f5260205ff3")) for _ in range(2)]
            # Echo the first input through STATICCALL. Observe the actual CALL
            # data, including omitted calls on checked arithmetic failures.
            echo = deploy(bytes.fromhex("6004355f5260205ff3"))

            def exercise(image, samples):
                addr = deploy(image.code, [(0, "addr", int(echo, 16)), (1, "addr", int(peers[0], 16))])
                gas = {}
                for n, words in samples.items():
                    tx = dict(base, to=addr, data="0x11223344"+word(n))
                    self.assertEqual(rpc.query(tx), (words is not None, "0x"))
                    receipt = rpc.send(tx)
                    self.assertEqual(receipt["status"], "0x0" if words is None else "0x1")
                    frame = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
                    expected = [("STATICCALL", echo, "0xaabbcc01"+word(n))]
                    if words is not None:
                        expected.append(("CALL", peers[0], "0xaabbcc02"+"".join(map(word, words))))
                    self.assertEqual([(c["type"], c["to"], c["input"]) for c in frame["calls"]], expected)
                    gas[n] = int(receipt["gasUsed"], 16)
                return gas

            for name, tests, outputs, saved, samples in arithmetic_cases():
                with self.subTest(case=name):
                    with without_last_use():
                        old = arithmetic_path(tests, outputs)
                    prior = exercise(old, samples)
                    current = exercise(arithmetic_path(tests, outputs), samples)
                    for n, values in samples.items():
                        if values is not None:
                            self.assertEqual(prior[n] - current[n], 3 * saved)
                        else:
                            self.assertLessEqual(current[n], prior[n])

            with without_last_use():
                old = deep_path(13)
            exercise(old, {5: [5, 7, 20]})
            exercise(deep_path(13), {5: [5, 7, 20]})
            exercise(deep_path(14), {5: [5, 7, 21]})

            # Exactly the largest passing argument and its successor.
            # A wrapped product must be rejected before calling the peer.
            for k in (17, 2**256 - 1):
                out = scale_image(["lit", k], ["arg", 0])
                addr = deploy(out.code, [(0, "addr", int(peers[0], 16))])
                limit = (2**256 - 1) // k
                for n in (0, limit, limit + 1):
                    receipt = rpc.send(dict(base, to=addr, data="0x11335577" + word(n)))
                    self.assertEqual(receipt["status"], "0x1" if n <= limit else "0x0")
                    frame = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
                    self.assertEqual([c["input"] for c in frame.get("calls", [])],
                                     ["0x12345678" + word(base["from"]) + word(k*n)] if n <= limit else [])

            for slots, sizes in ((1, 1), (2, 1), (1, 2), (2, 2)):
                out = send_image(3, slots, sizes)
                addr = deploy(out.code, [(i, "addr", int(p, 16)) for i, p in enumerate(peers)])
                receipt = rpc.send(dict(base, to=addr, data="0x11223344"))
                self.assertEqual(receipt["status"], "0x1")
                frame = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
                self.assertEqual([(c["type"], c["to"], c["input"]) for c in frame["calls"]],
                                 [("CALL", peers[i % slots], f"0xaabbcc0{i}" + word(base["from"]) + word(addr) * (i % sizes))
                                  for i in range(3)])

                flat = send_image(3, slots, sizes, expected_calls=10_000)
                target = deploy(flat.code, [(i, "addr", int(p, 16)) for i, p in enumerate(peers)])
                fast = rpc.send(dict(base, to=target, data="0x11223344"))
                self.assertEqual(fast["status"], "0x1")
                saved = int(receipt["gasUsed"], 16) - int(fast["gasUsed"], 16)
                self.assertEqual(saved, 3 * (24 + 3 * (slots + sizes - 2)) - 11)
                trace = rpc.call("debug_traceTransaction", fast["transactionHash"], {"tracer": "callTracer"})
                self.assertEqual([(c["to"], c["input"]) for c in trace["calls"]],
                                 [(c["to"], c["input"].replace(addr[2:], target[2:])) for c in frame["calls"]])

            # The very first STATICCALL falls through to the shared
            # helper, even for methods that share one physical body.
            for counts, savings in (((1,), [26]), ((2,), [63]), ((1, 2), [26, 74]),
                                    ((3, 3, 1), [100, 100, 37])):
                with without_mixed_inlining():
                    shared = mixed_image(counts)
                direct = mixed_image(counts, expected_calls=10_000)
                slots = [(i, "addr", int(p, 16)) for i, p in enumerate(peers)]
                addrs = [deploy(image.code, slots) for image in (shared, direct)]
                for i, gain in enumerate(savings):
                    gas = []
                    for addr in addrs:
                        receipt = rpc.send(dict(base, to=addr, data=f"0x{0x11223344+i:08x}"))
                        self.assertEqual(receipt["status"], "0x1")
                        gas.append(int(receipt["gasUsed"], 16))
                        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
                        self.assertEqual([(c["type"], c["to"], c["input"]) for c in trace["calls"]],
                                         [("STATICCALL", peers[i % 2], "0x12345678")] * counts[i] +
                                         [("CALL", peers[1 - i % 2], "0x10203040" + word(1))])
                    self.assertEqual(gas[0] - gas[1], gain)

            out = variable_width()
            addr = deploy(out.code, [(0, "addr", int(peers[0], 16))])
            receipt = rpc.send(dict(base, to=addr, data="0x11223344"))
            self.assertEqual(receipt["status"], "0x1")
            frame = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
            owner, me = word(base["from"]), word(addr)
            self.assertEqual([(c["type"], c["input"]) for c in frame["calls"]], [
                ("CALL", "0xaabbcc00" + owner + me + owner),
                ("STATICCALL", "0xaabbcc01" + me),
                ("CALL", "0xaabbcc02" + me + owner),
                ("CALL", "0xaabbcc03" + me + owner + word(1) + me)])

            # At the DUP boundary the same calculation must reach the
            # outgoing calldata and, if still live, the final SSTORE.
            for count, write in ((7, False), (7, True), (8, False), (9, False)):
                row = twin("batch", 0, 1, count=count)
                if write:
                    row["writes"] = [[2, f"temp{count+2}"]]
                out = compile_runtime(fixed_updates.Updates([]), methods={"batch": (0x11223344, 1, False)},
                                      sends=[row])
                addr = deploy(out.code, [(i, "addr", int(p, 16)) for i, p in enumerate(peers)])
                receipt = rpc.send(dict(base, to=addr, data="0x11223344"+word(2)))
                self.assertEqual(receipt["status"], "0x1")
                frame = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
                self.assertEqual([c["to"] for c in frame["calls"]], [peers[i] for i in (0, 1, 0, 0, 1)])
                result = 1 + count * 2
                self.assertEqual(frame["calls"][-1]["input"], "0xf01bae99"+owner+word(result))
                self.assertEqual(int(rpc.call("eth_getStorageAt", addr, "0x2", "latest"), 16),
                                 result if write else 0)

            # Retain the slot and argument across the checked path, then
            # consume the result of the last addition in the final store.
            out = compile_runtime(fixed_updates.Updates([]), methods={"redeem": (0x11335577, 1, False)},
                                  sends=[checked_request()])
            addr = deploy(out.code, [(0, "addr", int(peers[0], 16)), (3, "lit", 7)])
            receipt = rpc.send(dict(base, to=addr, data="0x11335577"+word(19)))
            self.assertEqual(receipt["status"], "0x1")
            frame = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
            call, = frame["calls"]
            self.assertEqual(call["input"], "0x12345678"+word(base["from"])+word(19)+word(7))
            self.assertEqual(int(rpc.call("eth_getStorageAt", addr, "0x3", "latest"), 16), 14)

            for size, terminal in ((32, "f3"), (0, "f3"), (31, "f3"), (33, "f3"), (64, "f3"), (32, "fd")):
                ok = size == 32 and terminal == "f3"
                peer = deploy(bytes.fromhex(f"602a5f5260{size:02x}5f{terminal}"))
                target = int(peer, 16)
                # A bad reply must stop the mixed sequence before its payment.
                addr = deploy(mixed_image((1,)).code, [(0, "addr", target), (1, "addr", int(peers[1], 16))])
                receipt = rpc.send(dict(base, to=addr, data="0x11223344"))
                self.assertEqual(receipt["status"], hex(int(ok)))
                trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
                expected = [("STATICCALL", peer, "0x12345678")]
                if ok:
                    expected.append(("CALL", peers[1], "0x10203040" + word(42)))
                self.assertEqual([(c["type"], c["to"], c["input"]) for c in trace["calls"]], expected)
                for rows in (reads, reads[:1], reads[1:], [SYNC | dict(name="funds", output=None)]):
                    methods = {r["name"]: METHODS[r["name"]] for r in rows}
                    out = remote_only(rows, methods)
                    addr = deploy(out.code, [(0, "lit", 7), (3, "addr", target), (5, "addr", target)])
                    for tag, _, view in methods.values():
                        tx = dict(base, to=addr, data=f"0x{tag:08x}")
                        self.assertEqual(rpc.query(tx), (ok, "0x" + (word(42) if view and ok else "")))
                        receipt = rpc.send(tx)
                        self.assertEqual(receipt["status"], hex(int(ok)))
                        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
                        call, = trace["calls"]
                        expected = "0xdd62ed3e" + word(addr) + word(base["from"]) if view and rows[0]["args"] else "0x18160ddd"
                        self.assertEqual((call["type"], call["to"], call["input"]), ("STATICCALL", peer, expected))
                        cached = rpc.call("eth_getStorageAt", addr, "0x0", "latest")
                        self.assertEqual(int(cached, 16), 42 if ok and not view else 7)

    def test_address_inputs(self):
        methods = {"funds": (0x12345678, 2, True), "sync": (0x22345679, 1, False)}
        rows = [FUNDS | dict(inputs=2, args=["arg1", "arg0", "arg1"]),
                SYNC | dict(inputs=1, args=["arg0", "self"])]
        out = remote_only(rows, methods)
        for i, pc in enumerate(out.body_pc):
            hint = lift_remote.trace(out.code, pc, effects=bool(i))
            self.assertEqual(hint.count("(.shr "), 2-i)
            self.assertEqual(hint.count("(.invoke "), 1)
        for bad in (dict(inputs=True), dict(inputs=-1), dict(inputs=8),
                    dict(inputs=0), dict(args=["arg01"]), dict(args=["arg2"])):
            with self.subTest(bad=bad):
                self.assertRaises(ValueError, remote_only, [rows[0] | bad, rows[1]], methods)

    def test_invalid_plans(self):
        for key, values in (("target", [-1, 2**256, True, None]), ("output", [-1, 2**256, False]),
                            ("tag", [-1, 2**32, True]), ("args", ["self", ["origin"], [1]])):
            for value in values:
                with self.subTest(key=key, value=value):
                    self.assertRaises(ValueError, remote_only, [FUNDS, SYNC | {key: value}])
        for rows in ([FUNDS, FUNDS, SYNC], [FUNDS, SYNC | {"output": None}],
                     [FUNDS | {"name": "unknown"}, SYNC], [FUNDS, {}]):
            self.assertRaises(ValueError, remote_only, rows)
        for head in ((1, 1, True), (1, 0, False), METHODS["sync"]):
            self.assertRaises(ValueError, remote_only, [FUNDS, SYNC], METHODS | {"funds": head})
        self.assertRaises(ValueError, compile_runtime, LOCAL, methods=LOCAL_METHODS,
                          getters=GETTERS, remotes=[FUNDS | {"name": "cached"}])


if __name__ == "__main__":
    unittest.main()
