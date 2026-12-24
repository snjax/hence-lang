"""Short Fixed dispatch, relocation at PC 256 and indexed short-input rejection."""
from hashlib import sha256
from itertools import permutations
import os
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts")]
import fixed_views
from auto_tune import sandbox
from backend import bucket, constructor, fixed, fixed_dispatch, fixed_placement, fixed_updates, generate, fixed_update_image
from backend.fixed_update_image import compile_runtime

TAGS = (0x01020304, 0x005b0001, 0x1122335b, 0x01020102)
# Perfect high and low tables. Only the low table leaves index zero free.
SHORT = (0x01000001, 0x18000002, 0x44000003, 0x75000004)
SKEW = (100, 20, 50, 100, 100, 100, 50, 100, 10, 10, 20, 10, 5)


def getters(tags, **kwargs):
    rows = fixed.Getters.parse([[f"g{i}", i, "uint256", None] for i in range(len(tags))])
    methods = {f"g{i}": (tag, 0, True) for i, tag in enumerate(tags)}
    return compile_runtime(fixed_updates.Updates([]), getters=rows, methods=methods,
                           order=reversed(methods), **kwargs)


def scaled(tags):
    """Force legacy branch scaling on the same selectors for A/B tests."""
    prefix = bucket.prefix

    def force(*args, **kwargs):
        if kwargs.get("absolute"):
            raise bucket.BranchOverflow("simulate a large jump table")
        return prefix(*args, **kwargs)

    with patch.object(bucket, "prefix", side_effect=force):
        return getters(tags)


def boundary(last_slot, tag=TAGS[2]):
    # A PUSH2 for the final slot instead of PUSH1 moves the next entry
    # from PC 255 to PC 256 before widening both branches.
    writes = [[0, ["lit", 1 << 56]]] + [[i, ["arg", 0]] for i in (*range(1, 33), last_slot)]
    fill = dict(name="fill", selector=TAGS[1], types=["uint256"], tests=[], writes=writes, logs=[])
    save = fill | dict(name="save", selector=tag, writes=[[0, ["arg", 0]]])
    return compile_runtime(fixed_updates.Updates([fill, save]), order=["save", "fill"])


class Dispatch(unittest.TestCase):
    def check_linear(self, out, tags, width, miss):
        self.assertEqual((out.mode, out.encoding), ("high", f"linear{8 * width}"))
        self.assertEqual([tag for tag, *_ in out.arms], list(tags))
        prefix = f"5f5c60{miss:02x}575f3560e01c"
        for tag, pc, body, _ in out.arms:
            self.assertIn(pc, generate.jumpdests(out.code))
            self.assertEqual(out.code[body-3:body], bytes([0x60, miss, 0x57]))
            target = pc - (8 if tag % 256 == 0 else 0)
            self.assertIn(target, generate.jumpdests(out.code))
            prefix += f"8063{tag:08x}14{0x5f + width:02x}{target:0{2*width}x}57"
        self.assertEqual(out.code[:miss+4], bytes.fromhex(prefix + "5b5f5ffd"))
        plan = dict(width=257, types=[], bindings=[])
        _, cert = fixed_views.certificate("Example", plan, out, "native")
        table = out.certificate(methods="methods", storage="store", events="events")
        for text in (cert, table):
            self.assertIn(f"mode := .high, encoding := .{out.encoding}, methods := [", text)

    def test_linear8(self):
        for count, miss in [(1, 20), (2, 30), (3, 40)]:
            tags = TAGS[:count]
            self.check_linear(getters(tags), tags[::-1], 1, miss)

    def test_zero_suffix(self):
        short = getters([0, 0x12000000, TAGS[1]])
        wide = boundary(256, 0x12345600)
        indexed = getters([0, 0x12000000, 0x12340000, 0x12345600, TAGS[1]])
        self.check_linear(short, [TAGS[1], 0x12000000, 0], 1, 40)
        self.check_linear(wide, [0x12345600, TAGS[1]], 2, 32)
        self.assertEqual(indexed.encoding, "absolute")
        for out in (short, wide, indexed):
            for tag, pc, _, _ in out.arms:
                guard = bytes.fromhex(f"5b6004361060{out.code[3]:02x}57")
                self.assertEqual(out.code[pc-8:pc] == guard, tag % 256 == 0)

    def test_relocation(self):
        narrow, wide = boundary(255), boundary(256)
        self.assertEqual(narrow.arms[0][1], 255)
        self.assertEqual(wide.arms[0][1], 258)
        self.check_linear(narrow, [TAGS[2], TAGS[1]], 1, 30)
        self.check_linear(wide, [TAGS[2], TAGS[1]], 2, 32)

    def test_prepared_relocations(self):
        # Include both directions, an alias, a prefix relocation and a
        # forward jump which grows by one byte on crossing PC 255.
        body = generate.Image()
        body.emit("g.landing: start: DEST 0 @reject JUMPI @end JUMP 0xabcd POP end: DEST @start JUMP")
        prepared = body.prepared()
        self.assertNotEqual(prepared.source, body.source)
        methods = {"g": (TAGS[0], 0, True)}
        widths = set()
        for size in range(237, 261):
            for miss in (0, 5, size - 1):
                raw = generate.Image(["0"] * miss + ["reject:"] + ["0"] * (size - miss) + body.source)
                code = raw.link()
                trial = bucket.fixed_layout(prepared, methods, bytes(size), reject_pc=miss)
                self.assertEqual(trial, (code, raw.labels, {TAGS[0]: size}))
                widths.add(raw.labels["end"] - size)
        self.assertGreater(len(widths), 1)
        self.assertEqual((prepared.labels, body.labels), ({}, {}))
        table = generate.Image()
        table.emit("TABLE 1 0xff ADD ALIGN2 arm: DEST 0 0 REVERT")
        self.assertEqual(table.prepared().link(["arm"] * 32), table.link(["arm"] * 32))
        for text, reason in (("0 @absent JUMP", "undefined label"),
                             ("a: DEST 0 a: STOP", "duplicate label")):
            with self.assertRaisesRegex(ValueError, reason):
                generate.Image(text.split()).prepared().link()

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for kernel checks")
    def test_router_bytes(self):
        source = ["import Hence.IR.GatedBucket", "open Hence IR",
                  "set_option maxRecDepth 16000", "set_option maxHeartbeats 4000000"]
        for slot in (255, 256):
            out = boundary(slot)
            rows = ", ".join(f"⟨{tag}, {pc}⟩" for tag, pc, *_ in out.arms)
            source.extend([
                f"def p{slot} : Bucket.Plan := {{ mode := .high, encoding := .{out.encoding}, "
                f"methods := [{rows}], fallback := none }}",
                f"def c{slot} : EVM.Bytes := {list(out.code)}",
                f"example : GatedBucket.check c{slot} p{slot} = true := by decide +kernel",
            ])
            # Lock target, shift count, tag, jump width, jump target.
            for pc in (3, 8, 14, 17, 18):
                source.append(f"example : GatedBucket.check (c{slot}.set {pc} {out.code[pc] ^ 1}) "
                              f"p{slot} = false := by decide +kernel")
        for n, out in enumerate((getters([0]), boundary(256, 0x12345600),
                                 getters([*TAGS[:3], 0x12340000]),
                                 getters([0x25000001, 0x44000002, 0x75000003, 0x12000000],
                                         price_headers=True, minimax_dispatch=True))):
            rows = ", ".join(f"⟨{t}, {pc}⟩" for t, pc, *_ in out.arms)
            tag, pc, *_ = out.arms[0]
            width = 1 if out.encoding == "linear8" else 2
            landing = pc - 8
            dest = out.code.index(b"\x80\x63" + tag.to_bytes(4, "big") +
                                  bytes([0x14, 0x5f + width])) + 8
            source.extend([
                f"def plan{n} : Bucket.Plan := {{ {out.routing}, methods := [{rows}], fallback := none }}",
                f"def code{n} : EVM.Bytes := {list(out.code)}",
                f"example : GatedBucket.check code{n} plan{n} true = true := by decide +kernel",
                f"example : GatedBucket.check code{n} plan{n} = false := by decide +kernel",
            ])
            # Reject any jump past the size guard, shorter length check or wrong reject PC.
            for k, b in [(dest + width - 1, pc % 256), (landing + 2, 3), (landing + 6, 0)]:
                source.append(f"example : GatedBucket.check (code{n}.set {k} {b}) "
                              f"plan{n} true = false := by decide +kernel")
        out = getters(SHORT)
        rows = ", ".join(f"⟨{tag}, {pc}⟩" for tag, pc, *_ in out.arms)
        source.extend([
            f"def shortPlan : Bucket.Plan := {{ {out.routing}, methods := [{rows}], fallback := none }}",
            f"def shortCode : EVM.Bytes := {list(out.code)}",
            "example : GatedBucket.check shortCode shortPlan true = true := by decide +kernel",
            "example : GatedBucket.check shortCode { shortPlan with encoding := .indexed } true = false := by decide +kernel",
            # Corrupt the jump itself, the table entry for zero and the AND mask independently.
            "example : GatedBucket.check (shortCode.set 48 87) shortPlan true = false := by decide +kernel",
            "example : GatedBucket.check (shortCode.set 11 15) shortPlan true = false := by decide +kernel",
            "example : GatedBucket.check (shortCode.set 45 30) shortPlan true = false := by decide +kernel",
        ])
        big = getters(range(1, 16))
        rows = ", ".join(f"⟨{tag}, {pc}⟩" for tag, pc, *_ in big.arms)
        source.extend([
            f"def bigPlan : Bucket.Plan := {{ {big.routing}, methods := [{rows}], fallback := none }}",
            f"def bigCode : EVM.Bytes := {list(big.code)}",
            "example : GatedBucket.check bigCode bigPlan true = true := by decide +kernel",
            "example : GatedBucket.check bigCode { bigPlan with encoding := .absolute } true = false := by decide +kernel",
        ])
        for n in (0, 275, 10000):
            out = getters(range(1, 11), expected_calls=n)
            rows = ", ".join(f"⟨{t}, {pc}⟩" for t, pc, *_ in out.arms)
            source.extend([
                f"def forecast{n} : Bucket.Plan := {{ {out.routing}, methods := [{rows}], fallback := none }}",
                f"example : GatedBucket.check {list(out.code)} forecast{n} true = true := by decide +kernel",
            ])
        for i, out in enumerate((
            getters(range(1, 11), expected_calls=275, call_weights={f"g{j}": 4 if j < 5 else 3 for j in range(10)}),
            getters(range(1, 23), expected_calls=0),
            getters(range(1, 24), expected_calls=0),
            getters(range(1, 65), call_weights={"g0": 1, "g1": 3, "0x000000ff": 2}),
            getters(range(1, 16), expected_calls=10000),
            getters([0, 2, 3], call_weights={"g0": 1}),
            getters(SHORT[:3], minimax_dispatch=True, call_weights={"g0": 100, "0x10000001": 4}),
            getters(SHORT, call_weights={"0xf8000001": 2000}),
            getters(range(1, 14), call_weights={f"g{i}": n for i, n in enumerate(SKEW)}),
            getters(range(1, 17), expected_calls=3000, place_methods=True,
                    call_weights={f"g{i}": 1 for i in range(4)}),
        )):
            rows = ", ".join(f"⟨{t}, {pc}⟩" for t, pc, *_ in out.route_arms)
            source.extend([
                f"def ranked{i} : Bucket.Plan := {{ {out.routing}, methods := [{rows}], fallback := none }}",
                f"def linked{i} : EVM.Bytes := {list(out.code)}",
                f"example : GatedBucket.check linked{i} ranked{i} true = true := by decide +kernel",
                f"example : GatedBucket.check (linked{i}.set 3 0) ranked{i} true = false := by decide +kernel",
            ])
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "CheckSelector.lean"
            path.write_text("\n".join(source) + "\n")
            subprocess.run(["lake", "env", "lean", "--trust=0", path], cwd=ROOT, check=True)

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for replay")
    def test_fixed_package(self):
        # Actual ABI selectors with a zero suffix, both query and update.
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "ZeroCount.lean"
            source.write_text((ROOT / "examples/fixed/Count.lean").read_text()
                              .replace("contract Count", "contract ZeroCount")
                              .replace(" count(", " count1(")
                              .replace(" increase(", " increase68("))
            package = Path(tmp) / "Package"
            for action in ("build", "verify"):
                subprocess.run([sys.executable, "scripts/hence_alpha.py", action, source, package,
                                "--engine", "fixed"], cwd=ROOT, check=True)
            code = bytes.fromhex((package / "runtime.hex").read_text())
            for tag in (0x7477f700, 0x557efb00):
                at = code.index(b"\x80\x63" + tag.to_bytes(4, "big"))
                self.assertEqual(code[at+7], 0x60)
                landing = code[at+8]
                self.assertEqual(code[landing:landing+8],
                                 bytes.fromhex(f"5b6004361060{code[3]:02x}57"))

    def test_inline_exits(self):
        for n in range(1, 7):
            with self.subTest(n=n):
                out = getters(range(1, n + 1))
                self.assertEqual(out.code.count(bytes.fromhex("5f52595ff3")), n if n <= 3 else 1)
                actions = [dict(name=f"f{i}", selector=i+1, types=["uint256"], tests=[],
                                writes=[[i, ["arg", 0]]], logs=[]) for i in range(n)]
                out = compile_runtime(fixed_updates.Updates(actions))
                # SSTORE itself enforces write protection on plain setters.
                self.assertNotIn(bytes.fromhex("5f5f5d"), out.code)
                for body in out.body_pc:
                    self.assertTrue(out.code.startswith(bytes.fromhex("600435"), body))
                self.assertEqual(out.code.count(bytes.fromhex("5500")), n)

    def test_indexed(self):
        out = getters(TAGS)
        self.assertEqual((out.encoding, out.code[3]), ("absolute", 49))
        self.assertEqual(out.routing, "mode := .low, encoding := .absolute")
        self.assertEqual(out.code[47:49], bytes.fromhex("1a56"))
        old = scaled(TAGS)
        self.assertEqual(len(old.code) - len(out.code), 10)
        self.assertEqual((old.encoding, old.code[3]), ("indexed", 56))
        self.assertEqual(old.routing, "mode := .low")
        self.assertEqual(out.code.count(bytes.fromhex("5f52595ff3")), 1)  # shared MSIZE return
        # Reconstruct the original shared-return image (before the shared
        # load) and pin the original scaled router bytes as well.
        with patch.object(fixed_dispatch, "prefer_direct", return_value=False):
            old_scaled = scaled(TAGS)
            old_absolute = getters(TAGS)
        self.assertEqual(getters(TAGS, match_code=old_absolute.code), old_absolute)
        self.assertEqual(len(old_absolute.code) - len(out.code), 6)
        self.assertEqual(sha256(old_scaled.code).hexdigest(),
                         "0640123b4fb0be492d5bac9a44fb79e0218ce7a190b3e35001fd7ca133e97cd9")

    def test_absolute_limit(self):
        small, big = getters(range(1, 15)), getters(range(1, 16))
        self.assertEqual((small.encoding, max(small.code[11:43])), ("absolute", 248))
        self.assertEqual((big.encoding, max(big.code[11:43]) * 4), ("indexed", 284))
        self.assertEqual(big, scaled(range(1, 16)))
        self.assertGreater(min(small.body_pc), 255)  # only the bucket start must fit
        # Include collisions for bucket heads exactly at PC 255 and PC 256.
        tags = [*range(1, 14), 33, 34]
        image = bucket.prefix(dict.fromkeys(tags, 0), None, "low", gate=True, absolute=True)
        self.assertEqual(image[11 + 13], 255)
        self.assertEqual(image[255], 0x5b)
        tags = [*range(1, 6), *(1 + 32 * k for k in range(1, 14))]
        with self.assertRaises(bucket.BranchOverflow):
            bucket.prefix(dict.fromkeys(tags, 0), None, "low", gate=True, absolute=True)

    def test_short_index(self):
        out = getters(SHORT)
        self.assertEqual(out.mode, "low")
        self.assertEqual(out.code[11], out.code[3])  # index zero goes straight to REVERT
        self.assertEqual(out.code[43:47], bytes.fromhex("81601f16"))
        # Preserve the ordinary choice if low bits collide or occupy index zero.
        for late in (0x75000021, 0x75000020):
            self.assertEqual(getters([*SHORT[:3], late]).mode, "high")

    def test_placement(self):
        # Keep the fallthrough edge and the implicit STOP at end of code.
        cold = "a.landing: DEST " + "0 POP " * 104 + " STOP"
        hot = "b.landing: DEST 1 @b.landing JUMPI next: 0 POP STOP"
        tail = "c.landing: DEST @b.landing @b.landing"
        image = generate.Image((cold + " " + hot + " " + tail).split())
        names = {name: name for name in "abc"}
        placed = fixed_placement.propose(image, names, guarded=True)
        self.assertEqual(placed.source, (hot + " " + cold + " " + tail).split())
        self.assertIsNone(fixed_placement.propose(placed, names, guarded=True))

    def test_relocation_reuse(self):
        # Relocation depends on prefix length and the reject PC. The prefix
        # itself still depends on the order and the selected hash function.
        assemble = fixed_update_image._assemble

        def uncached(body, methods, names, tags, mode, width, guarded, mixed_jumps=False, layouts=None):
            return assemble(body, methods, names, tags, mode, width, guarded, mixed_jumps)

        for n in (13, 37):
            tags = [(0xab54cd91*i + 0xb4652539) % 2**32 for i in range(n)]
            args = dict(expected_calls=150, call_weights={"g0": 4, "g1": 8, "g3": 2},
                        place_methods=True, mixed_jumps=True)
            with patch.object(bucket, "fixed_layout", wraps=bucket.fixed_layout) as calls:
                image = getters(tags, **args)
                count = calls.call_count
                calls.reset_mock()
                with patch.object(fixed_update_image, "_assemble", uncached):
                    self.assertEqual(getters(tags, **args), image)
                self.assertLess(count, calls.call_count)
            self.assertEqual(getters(tags, match_code=image.code), image)

    def test_reuse_selector_search(self):
        # A collision in the low table triggers the default hash search.
        # Several bodies are ranked for this ABI, including a packed entry.
        tags = (1, 2, 3, 4, 6, 33)
        args = dict(guarded=False, expected_calls=100, packed_entry=True, place_methods=True)
        with patch.object(bucket, "choose", wraps=bucket.choose) as search, \
             patch.object(generate, "push", wraps=generate.push) as push:
            image = getters(tags, **args)
            self.assertEqual(search.call_count, 1)
            count = push.call_count
            push.reset_mock()
            with patch.object(generate.Image, "prepared", lambda image: image):
                self.assertEqual(getters(tags, **args), image)
            self.assertLess(count, push.call_count)
            self.assertEqual(search.call_count, 2)  # No state shared across builds.
        self.assertEqual(getters(tags, guarded=False, match_code=image.code), image)

    def test_filter_wrong_bodies_before_ranking(self):
        # Include an unsized selector ending in zero, mixed PUSH1/2 PCs,
        # bucket collisions, scaled destinations and a direct entry.
        for n, calls, guarded in ((3, 100, True), (13, 0, True), (15, 10000, True),
                                  (23, 0, False), (37, 1000, True), (64, 10000, False)):
            tags = [0] + [(0xab54cd91*i + 0xb4652539) % 2**32 for i in range(1, n)]
            with self.subTest(n=n):
                image = getters(tags, expected_calls=calls, mixed_jumps=True, guarded=guarded)
                self.assertEqual(getters(tags, match_code=image.code, guarded=guarded), image)
                stub, miss = fixed_update_image._body_hint(image.code, {str(t): (t, 0, True) for t in tags}, guarded)
                self.assertEqual(image.code[miss:miss+4], bucket.refusal(None))
                self.assertEqual(len(stub), min(pc - (8 if tag % 256 == 0 else 0)
                                                for tag, pc, *_ in image.arms))
                wrong = image.code[:-1] + bytes([image.code[-1] ^ 1])
                with patch.object(fixed_dispatch, "choose", side_effect=AssertionError("priced a wrong body")):
                    with self.assertRaisesRegex(ValueError, "differs from local compilation"):
                        getters(tags, match_code=wrong, guarded=guarded)

    def test_skewed_chains(self):
        # Four hot methods lead the four short chains. Cold hits can
        # cost more, so both the depth bound and the forecast matter.
        tags = list(range(1, 17))
        profile = dict(expected_calls=3000, call_weights={f"g{i}": 1 for i in range(4)})
        base = getters(tags, **profile)
        placed = getters(tags, place_methods=True, **profile)
        self.assertEqual((placed.mode, placed.encoding), (4, "absolute"))
        self.assertEqual(len(placed.code), len(base.code) - 16)
        weights = {tag: int(tag <= 4) for tag in tags}

        def cost(out):
            return fixed_dispatch.routing(out.dispatch_tags, out.mode, out.encoding, weights)
        self.assertEqual(cost(base), cost(placed))
        self.assertEqual(getters(tags, match_code=placed.code), placed)
        self.assertEqual(getters(tags, match_code=base.code), base)
        with self.assertRaisesRegex(ValueError, "differs from local compilation"):
            getters(tags, match_code=placed.code[:-1] + bytes([placed.code[-1] ^ 1]))
        with self.assertRaises(ValueError):
            getters(tags, place_methods=1, **profile)

    def test_compact_sequences(self):
        # Check a zero slot, then pass the difference between an external
        # answer and an argument to another contract. No protocol names.
        step = dict(target=1, tag=0x10100202, args=["sender", "temp1"],
                    before=[["sub", ["temp", 0], ["arg", 0]]])
        action = dict(name="adjust", target=0, tag=0x10100203, args=["self"], reads=[0],
                      types=["uint256"], writes=[], before=[["eq", ["slot", 2], ["lit", 0]]],
                      following=[step])

        def build(**options):
            return compile_runtime(fixed_updates.Updates([]), methods={"adjust": (0xabcdef12, 1, False)},
                                   sends=[action], **options)

        standard = build()
        short = build(compact_sequences=True)
        self.assertEqual(len(standard.code) - len(short.code), 5)
        for image in (standard, short):
            self.assertEqual(build(match_code=image.code), image)
            proof = fixed_views.call_methods("Example", image, [action])
            self.assertEqual(".binary .sub" in proof, image is short)
            self.assertEqual("Remote.subValue" in proof, image is short)
        # Reversing the comparison preserves length, but changes semantics.
        broken = short.code.replace(bytes.fromhex("818110"), bytes.fromhex("818111"))
        with self.assertRaisesRegex(ValueError, "differs from local compilation"):
            build(match_code=broken)
        with self.assertRaises(ValueError):
            build(compact_sequences=1)
        with self.assertRaises(ValueError):
            build(match_code=short.code, compact_sequences=True)

    def test_compact_sequences_only_skip_the_exact_snapshot(self):
        def guarded(n, limit):
            step = dict(target=1, tag=0x10100202, args=["sender", "arg0"])
            effect = dict(tests=[["sub", ["slot", 2], ["arg", 0]]],
                          writes=[[2, ["temp", 1]]], logs=[])
            action = dict(name="withdraw", target=0, tag=0x10100203, args=["self"], reads=[0],
                          types=["uint256", "uint256"], writes=[], before=[["le", n, limit]],
                          following=[step], effect=effect)
            spec = dict(methods={"withdraw": (0xabcdef12, 2, False)}, sends=[action])
            out = compile_runtime(fixed_updates.Updates([]), compact_sequences=True, **spec)
            replay = compile_runtime(fixed_updates.Updates([]), match_code=out.code, **spec)
            self.assertEqual(out, replay)
            return (bytes.fromhex("818110") in out.code or bytes.fromhex("80919003809110") in out.code)

        n, slot = ["arg", 0], ["slot", 2]
        self.assertFalse(guarded(n, slot))
        self.assertTrue(guarded(slot, n))
        self.assertTrue(guarded(["arg", 1], slot))
        self.assertTrue(guarded(n, ["slot", 3]))
        # A fresh SLOAD must keep its guard, even at the original index.
        with patch.object(fixed_update_image.fixed_sends, "_mixed_slots", return_value=set()):
            self.assertTrue(guarded(n, slot))

    def test_header_order(self):
        # Force a conflict between the cheapest hit order and the smallest
        # maximum over landed methods. Exhaust all orders for this small API.
        tags = [0x12000000, 0x12000020, 0x12000040, 0x15000000, 0x12000041]
        weights = dict(zip(tags, (1, 7, 14, 2, 2)))
        arms = [(t, 0, 0, w) for t, w in zip(tags, (36, 4, 4, 4, 68))]
        fees = fixed_dispatch.header_prices(arms)
        self.assertEqual([fees[t] for t in tags], [51, 18, 18, 40, 29])
        for mode, encoding in (("high", "linear8"), ("high", "absolute"),
                               ("low", "indexed"), (5, "absolute")):
            for minimax in (False, True):
                def objective(order):
                    cost = fixed_dispatch.hits(order, mode, encoding, weights)
                    if not minimax:
                        return 0, cost
                    hits = [(fixed_dispatch.hits(order, mode, encoding, dict.fromkeys(tags, 0) | {t: 1})
                             + fees[t]) for t in order]
                    peak = max(fixed_dispatch.worst(order, mode, encoding), max(hits))
                    self.assertEqual(fixed_dispatch.header_peak(order, mode, encoding, arms), peak)
                    return peak, cost

                chosen = fixed_dispatch.rank_headers(tags, mode, encoding, arms, weights, minimax)
                self.assertEqual(objective(chosen), min(map(objective, permutations(tags))))

    def test_header_dispatch(self):
        for tags in ([1, 2, 0x100], [*TAGS, 0x12000000], [*SHORT, 0x70000000]):
            out = getters(tags, price_headers=True, minimax_dispatch=True, call_weights={"g0": 50})
            self.assertEqual(getters(tags, match_code=out.code), out)
            with self.assertRaisesRegex(ValueError, "build hint"):
                getters(tags, price_headers=True, match_code=out.code)
        self.assertEqual(getters([0x100, 1, 2], price_headers=True).dispatch_tags, (0x100, 2, 1))
        self.assertEqual(getters([0x100, 1, 2], expected_calls=0).dispatch_tags, (2, 1, 0x100))
        with self.assertRaisesRegex(ValueError, "boolean"):
            getters(SHORT, price_headers=1)

    def test_minimax_dispatch(self):
        # Ensure the profile only influences compilation. The three-method
        # table loses on average at any volume, yet improves the final hit.
        for tags, peak in ((SHORT[:2], 55), (SHORT[:3], 68), (range(1, 9), 68),
                           (range(1, 24), 74), (range(1, 65), 96)):
            out = getters(tags, minimax_dispatch=True, call_weights={"g0": 100, "0x10000001": 4})
            self.assertEqual(fixed_dispatch.worst(out.dispatch_tags, out.mode, out.encoding), peak)
            self.assertEqual(getters(tags, match_code=out.code), out)
            if len(tags) == 3:
                self.assertEqual(getters(tags, expected_calls=10000).encoding, "linear8")
                self.assertEqual(out.encoding, "absolute")
                for pc in (3, 11, 49, len(out.code)-1):
                    with self.assertRaisesRegex(ValueError, "differs from local compilation"):
                        getters(tags, match_code=out.code[:pc] + bytes([out.code[pc] ^ 1]) + out.code[pc+1:])
        with self.assertRaises(ValueError):
            getters(SHORT, minimax_dispatch=1)
        with self.assertRaisesRegex(ValueError, "only applies when building"):
            getters(SHORT, match_code=out.code, minimax_dispatch=True)
        with self.assertRaisesRegex(ValueError, "--zero-transfer-percent requires"):
            getters(SHORT, minimax_dispatch=True, zero_transfer_percent=10)

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for receipts")
    def test_minimax_unknown(self):
        with sandbox() as (rpc, _, _):
            base = {"from": rpc.call("eth_accounts")[0], "gas": hex(2_000_000)}
            for n in (2, 8, 23, 64):
                tags = list(range(1, n + 1))
                out = getters(tags, minimax_dispatch=True)
                create = "0x" + constructor.creation(out.code, [], []).hex()
                addr = rpc.send(dict(base, data=create))["contractAddress"]
                # One non-method selector per reachable chain, with
                # non-zero and equal calldata charges. Include empty cells.
                measured = []
                for i in range(32):
                    tag = 0x11111120 + i
                    tx = dict(base, to=addr, data=f"0x{tag:08x}")
                    failed = rpc.send(tx)
                    self.assertEqual(failed["status"], "0x0")
                    # Exclude intrinsic, lock check and JUMPDEST PUSH0 PUSH0 REVERT.
                    charge = int(failed["gasUsed"], 16) - 21064 - 115 - 5
                    counts = dict.fromkeys(tags, 0) | {tag: 1}
                    self.assertEqual(charge, fixed_dispatch.routing(tags, out.mode, out.encoding, counts))
                    measured.append(charge)
                self.assertEqual(max(measured), fixed_dispatch.worst(tags, out.mode, out.encoding))

    def test_forecast(self):
        # Consecutive tags exercise the divisor-5 table with five pairs.
        for n in range(3, 24):
            tags = range(1, n+1)
            original = getters(tags)
            with patch.object(fixed_dispatch, "choose", side_effect=AssertionError):
                self.assertEqual(getters(tags, match_code=original.code), original)
            compact = getters(tags, expected_calls=0)
            if n == 3:
                self.assertEqual(len(original.code) - len(compact.code), 5)
                self.assertEqual(getters(tags, match_code=compact.code), compact)
                self.assertEqual(getters(tags, expected_calls=10000), original)
            elif 4 <= n <= 22:
                self.assertLess(len(compact.code), len(original.code))
                self.assertIn(compact.encoding, ("linear8", "linear16"))
                self.assertEqual(getters(tags, match_code=compact.code), compact)
                fast = getters(tags, expected_calls=10000)
                self.assertEqual(getters(tags, match_code=fast.code), fast)
                self.assertEqual(fast.code.count(bytes.fromhex("5f52595ff3")), n)
                if n == 15:
                    # Two short chains fit under PC 256, beating a scaled perfect table.
                    self.assertEqual((fast.encoding, fast.mode), ("absolute", 13))
                    self.assertEqual(fixed_dispatch.hits(tags, fast.mode, fast.encoding), 929)
                    self.assertEqual(fixed_dispatch.hits(tags, original.mode, original.encoding), 945)
                else:
                    self.assertEqual((fast.encoding, fast.mode), (original.encoding, original.mode))
            else:
                self.assertEqual(n, 23)
                self.assertLess(len(compact.code), len(original.code))
                self.assertEqual((compact.encoding, compact.mode), ("absolute", 3))
                self.assertEqual(getters(tags, match_code=compact.code), compact)
        tags = range(1, 11)
        middle = getters(tags, expected_calls=275)
        self.assertEqual((middle.encoding, middle.mode), ("absolute", 5))
        self.assertEqual(getters(tags, match_code=middle.code), middle)
        with self.assertRaisesRegex(ValueError, "differs from local compilation"):
            getters(tags, match_code=middle.code[:-1])
        # Both tables have equal hit and deployment cost. Misses can break
        # the tie: the low bucket is occupied and the high one is empty.
        ordinary = getters(SHORT)
        self.assertEqual(ordinary.mode, "low")
        targets = {tag: pc for tag, pc, *_ in ordinary.arms}
        high = bucket.prefix(targets, None, "high", gate=True, absolute=True)
        other = high + ordinary.code[len(high):]
        winner = getters(SHORT, call_weights={"0xf8000001": 2000})
        self.assertEqual(winner.code, other)
        self.assertEqual(getters(SHORT, match_code=other), winner)
        # Route an unrecognised selector into a method chain. The verifier
        # must reconstruct every entry, including those for empty buckets.
        bad = bytearray(other)
        bad[11 + 31] = bad[11]
        with self.assertRaisesRegex(ValueError, "differs from local compilation"):
            getters(SHORT, match_code=bytes(bad))
        for calls in (-1, True, 1.5):
            with self.assertRaises(ValueError):
                getters(tags, expected_calls=calls)

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for receipts")
    def test_forecast_cost(self):
        tags = range(1, 11)
        plan = dict(types=["address"], bindings=[(0, "arg", 0)])
        deltas = set()
        scores = []
        with sandbox() as (rpc, _, _):
            base = {"from": rpc.call("eth_accounts")[0], "gas": hex(2_000_000)}
            for n in (0, 275, 10000):
                out = getters(tags, expected_calls=n, creation_plan=plan)
                data = constructor.creation(out.code, **plan).hex() + f"{11:064x}"
                receipt = rpc.send(dict(base, data="0x" + data))
                self.assertEqual(receipt["status"], "0x1")
                deploy = int(receipt["gasUsed"], 16)
                hits = 0
                for tag in tags:
                    tx = dict(base, to=receipt["contractAddress"], data=f"0x{tag:08x}")
                    self.assertEqual(rpc.query(tx), (True, f"0x{11 if tag == 1 else 0:064x}"))
                    sent = rpc.send(tx)
                    self.assertEqual(sent["status"], "0x1")
                    hits += int(sent["gasUsed"], 16)
                scores.append((deploy, hits))
                # At high volume every load returns inline. The shared path
                # pays one DEST for the first arm and PUSH/JUMP/DEST elsewhere.
                overhead = 0 if n == 10000 else 1 + 12 * (len(tags) - 1)
                deltas.add((deploy - fixed_dispatch.deployment(out.code, plan),
                            hits - fixed_dispatch.hits(tags, out.mode, out.encoding) - overhead))
        self.assertEqual(len(deltas), 1)  # only constant components were omitted
        for i, n in enumerate((0, 275, 10000)):
            costs = [d * len(tags) + h * n for d, h in scores]
            self.assertEqual(costs.index(min(costs)), i)

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for receipts")
    def test_getter_exits(self):
        plan = dict(types=[], bindings=[(slot, "lit", 51 + slot) for slot in range(5)])
        with sandbox() as (rpc, _, _):
            base = {"from": rpc.call("eth_accounts")[0], "gas": hex(2_000_000)}
            # The first physical arm need not be the first declared getter.
            # Also exercise the all-indexed case and a zero-suffix selector.
            for count in (None, 2):
                rows = fixed.Getters.parse([["a", 1, "uint256", 2], ["b", 3, "uint256", count]])
                methods = {"a": (0x11223300, 1, True), "b": (0x12345678, int(count is not None), True)}

                def build(**opts):
                    return compile_runtime(fixed_updates.Updates([]), getters=rows, methods=methods,
                                           creation_plan=plan, **opts)

                inline, compact = build(), build(expected_calls=0)
                self.assertLess(len(compact.code), len(inline.code))
                self.assertEqual(build(match_code=compact.code), compact)
                dest = compact.code.index(bytes.fromhex("5b545f52595ff3"))
                bad = bytearray(compact.code)
                bad[dest+1] ^= 1
                with self.assertRaisesRegex(ValueError, "differs"):
                    build(match_code=bytes(bad))

                def run(out):
                    init = constructor.creation(out.code, **plan)
                    tx = rpc.send(dict(base, data="0x" + init.hex()))
                    self.assertEqual(tx["status"], "0x1")
                    target = dict(base, to=tx["contractAddress"])
                    prices = []
                    for row in rows.rows:
                        tag = f"0x{methods[row.name][0]:08x}"
                        for i in range(row.count or 1):
                            call = dict(target, data=tag + (f"{i:064x}" if row.count else ""))
                            self.assertEqual(rpc.query(call), (True, f"0x{51 + row.slot + i:064x}"))
                            prices.append(int(rpc.send(call)["gasUsed"], 16))
                        self.assertEqual(rpc.query(dict(target, data=tag[:-2])), (False, "0x"))
                        if row.count:
                            for suffix in ("", "00"*31, f"{row.count:064x}", "ff"*32):
                                self.assertEqual(rpc.query(dict(target, data=tag+suffix)), (False, "0x"))
                    return prices

                delta = [a - b for a, b in zip(run(compact), run(inline), strict=True)]
                self.assertEqual(delta, [12, 12, 1] if count is None else [1, 1, 12, 12])

    def test_bad_selectors(self):
        for tags in ((), (1, 1), (0, 0), (-1,), (True,), (2**32+1,)):
            with self.subTest(tags=tags), self.assertRaises(ValueError):
                getters(tags)

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for CREATE")
    def test_short_gas(self):
        out = getters(SHORT)
        targets = {tag: pc for tag, pc, *_ in out.arms}
        high = bucket.prefix(targets, None, "high", gate=True, absolute=True)
        with sandbox() as (rpc, _, _):
            base = {"from": rpc.call("eth_accounts")[0], "gas": hex(2_000_000)}

            def run(code):
                deploy = rpc.send(dict(base, data="0x" + constructor.creation(code, [], []).hex()))
                self.assertEqual(deploy["status"], "0x1")

                def gas(data, ok=False, value=0):
                    tx = dict(base, to=deploy["contractAddress"], data=data, value=hex(value))
                    self.assertEqual(rpc.query(tx), (ok, "0x" + "00" * (32 if ok else 0)))
                    receipt = rpc.send(tx)
                    self.assertEqual(receipt["status"], hex(int(ok)))
                    return int(receipt["gasUsed"], 16)

                hits = [gas(f"0x{t:08x}", not v, v) for t in SHORT for v in (0, 1)]
                short = [gas("0x" + suffix) for suffix in ("", "01", "1800", "440000", "ff")]
                # Full unknown selectors change collision sets, in both directions.
                unknown = [gas("0x81000001"), gas("0x01000010")]
                return deploy["gasUsed"], hits, short, unknown

            old = run(high + out.code[len(high):])
            new = run(out.code)
            legacy = run(scaled(SHORT).code)
            self.assertLess(int(new[0], 16), int(legacy[0], 16))
            for before, after in zip(legacy[1:], new[1:], strict=True):
                self.assertEqual([a - b for a, b in zip(before, after, strict=True)], [6] * len(after))
            self.assertEqual(new[:2], old[:2])  # deploy, normal calls and CALLVALUE
            self.assertEqual([a - b for a, b in zip(old[2], new[2])], [34, 34, 34, 34, 0])
            self.assertEqual([a - b for a, b in zip(old[3], new[3])], [-34, 34])

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for CREATE")
    def test_anvil(self):
        with sandbox() as (rpc, _, _):
            base = {"from": rpc.call("eth_accounts")[0], "gas": hex(2_000_000)}
            for tags in ([0], [0x12340000, TAGS[0]], [0, 0x12000000, 0x12340000, 0x12345600]):
                out = getters(tags)
                deployed = rpc.send(dict(base, data="0x" + constructor.creation(out.code, [], []).hex()))
                self.assertEqual(deployed["status"], "0x1")
                for tag in tags:
                    call = dict(base, to=deployed["contractAddress"], data=f"0x{tag:08x}")
                    for n in range(4):
                        self.assertEqual(rpc.query(dict(call, data=call["data"][:2+2*n])), (False, "0x"))
                    for suffix in ("", "112233"):
                        self.assertEqual(rpc.query(dict(call, data=call["data"]+suffix)),
                                         (True, "0x" + "00"*32))
                    self.assertEqual(rpc.query(dict(call, value="0x1")), (False, "0x"))
            for slot, last in ((255, TAGS[2]), (256, TAGS[2]), (256, 0x12345600)):
                out = boundary(slot, last)
                deployed = rpc.send(dict(base, data="0x" + constructor.creation(out.code, [], []).hex()))
                self.assertEqual(deployed["status"], "0x1")
                addr = deployed["contractAddress"]
                for tag, key in ((TAGS[1], slot), (last, 0)):
                    call = dict(base, to=addr, data=f"0x{tag:08x}{key+1:064x}")
                    self.assertEqual(rpc.send(call)["status"], "0x1")
                    self.assertEqual(int(rpc.call("eth_getStorageAt", addr, hex(key), "latest"), 16), key+1)
                    for invalid in ("0x", f"0x{tag >> 8:06x}", "0xdeadbeef", call["data"][:-2]):
                        self.assertEqual(rpc.query(dict(call, data=invalid)), (False, "0x"))
                    self.assertEqual(rpc.query(dict(call, value="0x1")), (False, "0x"))


if __name__ == "__main__":
    unittest.main()
