"""Real packages that call each other on Anvil: the scenarios of scripts/test_core_pool.py with the comparison of
scripts/test_core_examples.py.

The examples of a report call simple partners. Here a pool trades tokens that this compiler made too, a factory creates its
markets and a contract asks its library. A call that succeeds gets exactly what is promised: the bound of its method and
the gas that the called contracts used. The bound of a contract with a library includes the library. Then the answer, every
call between the contracts, the events, the ether, the whole storage of all contracts and the code of new ones are those of
the specifications. A call that a specification refuses has to fail with the right data and leave everything as it was,
also if it fails in a contract that was called.
"""
import contextlib
from dataclasses import replace
from functools import partial
import io
from unittest.mock import patch

import test_core_examples as examples
import test_core_pool as pool
import test_core_stock as stock_test
from backend.core import chain, interp
import core_tries
from core_expected import Contract, Expected, Revert, Solution, standing
from core_suite import swap, unchecked

SWAP, MARKET, TOKEN = "examples/core/Exchange.hence", "examples/core/uniswap/Exchange.hence", "examples/fixed/Token.hence"
POOL = [TOKEN, "examples/core/ThreePool.hence", "examples/core/CurveLP.hence"]
# One entry for every world: its sources in the order of the scenario, and how it runs.
WORLDS = {
    "Exchange and its tokens": ([TOKEN, SWAP], pool.exchange),
    "ThreePool, CurveLP and tokens": (POOL, lambda *parts: pool.pool3(*parts, 80, (10**18, 10**14))),
    "Factory, its markets and tokens": ([TOKEN, MARKET, "examples/core/uniswap/Factory.hence"], lambda *parts: pool.market(*parts, 80)),
    "Pot and its library": (["examples/core/Pot.hence"], lambda *parts: pool.twins(*parts, 80))}
# These compile a large contract twice more, or play many more calls.
LONG = {
    "ThreePool with a library, CurveLP and tokens": (POOL, lambda *parts: pool.pool3(*parts, 100, (10**18, 10**28), separate=True)),
    "ThreePool, CurveLP and tokens, longer": (POOL, lambda *parts: pool.pool3(*parts, 400)),
    "Factory, its markets and tokens, longer": (WORLDS["Factory, its markets and tokens"][0], lambda *parts: pool.market(*parts, 600))}
# A transaction gets this much gas when nothing is promised.
MOST = examples.MOST


class Difference(AssertionError):
    pass


class Packages(pool.Worlds):
    """The part of `Worlds` that the scenarios use, without the interpreter of the compiler. `total` counts the calls of all
    worlds: those that succeed, those that fail, and those of them where a called contract refused."""
    total = None

    def __init__(self, node, people):
        self.node, self.people, self.ref, self.client = node, people, Expected(None, {}), examples.Chain(node)
        self.specs, self.gas, self.bounds, self.codes, self.known = {}, {}, {}, {}, {}
        self.count = {True: 0, False: 0}

    # --- What the scenarios prepare ---

    def next(self, sender):
        return interp.create_address(sender, int(self.node.rpc("eth_getTransactionCount", chain.address(sender), "latest"), 16))

    def keep(self, a, spec, out):
        """What is known about the contract at A before it stands there."""
        spec = examples.placed(spec, out.hints)
        self.specs[a], self.codes[a] = spec, out.runtime
        self.bounds[a] = {m["signature"]: m["gas"]["max"] for m in out.hints["methods"]}
        if out.hints.get("receive"):
            self.bounds[a]["receive"] = out.hints["receive"]["gas"]["max"]
        return spec

    def deploy(self, sender, spec, out, *args, value=0):
        a = self.next(sender)
        self.ref.me, spec = a, self.keep(a, spec, out)
        data = out.creation + stock_test.encoded(spec["constructor"]["inputs"], args)
        shown = f"the creation of {spec['name']}"
        self.play(shown, sender, None, data, value, MOST, lambda: self.ref.create(spec, sender, args, value))
        return a

    def place(self, sender, out):
        a = self.next(sender)
        if self.client.send(sender, None, out.creation, 0, self.clock(), MOST) is None:
            raise Difference("a library cannot be deployed")
        # The specifications do not mention a library, and its gas is part of the bounds.
        self.client.hidden.add(a)

    def fund(self, a):
        """Every sender has enough."""

    def creates(self, spec, out):
        self.ref.creation[spec["name"]] = out.creation
        self.ref.plans[spec["name"]], self.known[spec["name"]] = examples.placed(spec, out.hints), out

    def child(self, a, spec, out):
        b = interp.create_address(a, self.ref.nonces.get(a, 1))
        self.keep(b, spec, out)
        return b

    def report(self, title, methods):
        """`transact` gives every call exactly what is promised. Here only a world without any promise is noticed."""
        assert any(gas for of in self.bounds.values() for gas in of.values()), f"{title}: the packages promise no gas"

    # --- One transaction ---

    def clock(self):
        self.node.now += 1
        return self.node.now

    def call(self, sender, a, name, *args, value=0):
        spec = self.specs[a]
        m = next(m for m in spec["methods"] if m["name"] == name)
        return self.transact(sender, a, f"{spec['name']}.{name}{args} value {value}", m["signature"], stock_test.request(m, args),
                             value, m, args)

    def ether(self, sender, a, value):
        return self.transact(sender, a, f"a payment of {value} to {self.specs[a]['name']}", "receive", b"", value)

    def transact(self, sender, a, shown, name, data, value, method=None, args=()):
        def run():
            self.ref.begin(sender)
            return self.ref.call(sender, a, name, *args, value=value)
        price = 21000 + examples.calldata(data)
        ok, reply = self.play(shown, sender, a, data, value, price + self.bounds[a].get(name, 0), run, method)
        if ok:
            self.reply = reply
            self.gas.setdefault(f"{self.specs[a]['name']}.{name.split('(')[0]}", []).append(self.used)
        else:
            self.failed = reply
        self.count[ok] += 1
        Packages.total[ok] += 1
        return ok

    def play(self, shown, sender, a, data, value, bound, run, method=None):
        """Send a transaction, let RUN say what the specification makes of it, and compare. Whether it succeeds, and its answer."""
        time, client, said = self.clock(), self.client, self.ref
        if a is None:
            receipt, fault = client.receipt(sender, a, data, value, time, MOST), None
        else:
            receipt, fault = client.exact(sender, a, data, value, time, bound)
        if fault and fault != "fails":
            raise Difference(f"{shown} {fault}")
        good, self.used = int(receipt["status"], 16) == 1, int(receipt["gasUsed"], 16)
        old = client.words
        client.storage(receipt)
        said.solution, said.time = Solution(said, client.words), time
        reply = client.answer(receipt)
        try:
            out = run()
            ok, want, whole = True, stock_test.answered(method, out) if method else b"", a is not None
        except Revert as e:
            # A caller answers with empty data when its callee fails, whatever the reason was.
            ok, (want, whole) = False, stock_test.failure(self.specs[a or said.me], str(e)) if e.why is not None else (b"", True)
        if ok != good:
            raise Difference(f"{shown} {'succeeds' if good else 'fails'}, the specification says otherwise")
        if whole and reply != want:
            raise Difference(f"{shown} returns {reply.hex()}, not {want.hex()}")
        if not ok:
            if client.words != old:
                raise Difference(f"{shown} fails and changes the storage")
            Packages.total["inside"] += client.refused(receipt)
            said.frames = client.frames(receipt)        # how far a failure comes before it stops is not said
        if found := client.differences(receipt, said):
            raise Difference(f"{shown}: {found[0]}")
        for b, contract in said.at.items():
            if b not in client.seen:
                client.seen.add(b)
                code = self.codes.get(b) or self.known[contract.spec["name"]].runtime
                if self.node.rpc("eth_getCode", chain.address(b), "latest") != "0x" + standing(contract, code).hex():
                    raise Difference(f"{shown}: the code of {contract.spec['name']} is another one")
        return ok, reply


def world(name):
    """Play one of the worlds, and then once more with each of its altered packages."""
    sources, scenario = (WORLDS | LONG)[name]
    paths = [examples.ROOT / p for p in sources]
    # The last one can create the others.
    parts = dict(zip([paths[-1], *paths[:-1]], core_tries.family(paths[-1], paths[:-1])))
    rows = [(examples.specified(path), parts[path]) for path in paths]

    def once(rows, name=None, change=None):
        """Play the scenario. It compiles the contract with a library itself, so what is changed about NAME is changed there too."""
        def apart(w, sender, spec):
            spec, out = placed(w, sender, spec)
            return spec, change(out) or out if spec["name"] == name else out
        placed, Packages.total = pool.apart, {True: 0, False: 0, "inside": 0}
        with contextlib.redirect_stdout(io.StringIO()), patch.object(pool, "Worlds", Packages), patch.object(pool, "apart", apart), \
                chain.anvil() as node:
            scenario(node, *rows)
        return Packages.total | {"floored": node.floored}
    total, noticed, wrong = once(rows), 0, []
    for text, *others in altered(rows):
        try:
            once(*others)
        except AssertionError:
            noticed += 1
        else:
            wrong.append(f"nobody notices {text}")
    return examples.Result(calls=total[True], wrong=wrong, altered=noticed, refused=total[False], inside=total["inside"], floored=total["floored"])


def altered(rows):
    """Packages that lose what they store, and callers that go on after a call that has failed: what is changed, all packages,
    the name of the changed contract, and the change for another package of it. The views of these packages never refuse, and
    the factory asks itself what would make a creation fail."""
    def other(old, code):
        return code and replace(old, runtime=code, creation=old.creation.replace(old.runtime, code))

    def lost(old):
        return other(old, swap(old.runtime, "SSTORE", "TSTORE"))

    def ignored(old, k):
        """The K-th call may fail. Another package has its calls at other places, but in the same number."""
        calls = [row["pc"] for row in old.hints["calls"] if row["kind"] == "call"]
        return other(old, unchecked(old.runtime, calls[k], old.hints["fail"])) if k < len(calls) else None

    for i, (spec, part) in enumerate(rows):
        changes = [(f"SSTORE replaced by TSTORE in {spec['name']}", lost)]
        for k, row in enumerate(row for row in part.hints["calls"] if row["kind"] == "call"):
            changes.append((f"that {spec['name']} ignores the failed call at pc {row['pc']}", partial(ignored, k=k)))
        for text, change in changes:
            if new := change(part):
                # Who creates it has the new code too, so only what it does is wrong.
                within = lambda x: x.replace(part.creation, new.creation)
                yield text, [(s, new if n == i else replace(p, runtime=within(p.runtime), creation=within(p.creation)))
                             for n, (s, p) in enumerate(rows)], spec["name"], change
