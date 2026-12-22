"""Keep the lifetime certificate after an equivalent edit, reject a different model."""
from pathlib import Path
from tempfile import TemporaryDirectory

from test_hence_gas import hence
from test_hence_market import edits, move_transitions, divergent_transition
from test_market import rejected
import verify_market as market


def variant(original):
    files = move_transitions(original)
    name = market.SOURCES[0]
    files[name] = edits(original)[name]
    actions = market.SOURCES[2]
    guard = b"      require registered == self"
    assert files[actions].count(guard) == 1
    files[actions] = files[actions].replace(guard, guard + b"\n" + guard)
    assert all(files[key] != value for key, value in original.items())
    return files


def main():
    raw = market.read(market.ROOT / "examples/historical", market.SOURCES)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        source, package = work / "src", work / "out"
        source.mkdir()
        for name, data in variant(raw).items():
            (source / name).write_bytes(data)
        args = source, package, "--engine", "market", "--trust", "native"
        report = hence(work, "build", *args)
        assert report["scope"] == "Market.ModelDelivery"
        histories = report["networkHistories"]
        assert histories["theorem"] == "Market.NetworkHistories"
        assert histories["funded"]["prefixes"] == "ServiceRoots.Prefixes"
        participants = histories["funded"]["participants"]
        assert participants["theorem"] == "Market.Replay.Book.Participants"
        assert participants["preflight"]["check"] == "Market.Replay.Book.preflight"
        assert participants["preflight"]["inputs"] == "requestsOnly"
        assert participants["budgeted"]["check"] == "Market.Replay.Book.budgeted"
        assert participants["budgeted"]["requires"] == [
            "Budget.check", *participants["preflight"]["requires"][1:]]
        assert participants["observed"]["check"] == "Market.Replay.Book.covers"
        assert participants["observed"]["requires"] == ["driveJournal", "ServiceRoots.inPlan"]
        next_local = participants["nextLocal"]
        assert next_local["prefixRequires"] == ["Book.ready", "Book.covers"]
        assert next_local["check"] == "Market.Replay.Next.check"
        assert next_local["sufficientFrameGas"] == 76115 and not next_local["minimumClaimed"]
        assert next_local["excludes"] == ["intrinsicGas", "accessListGas"]
        swap = participants["nextSwap"]
        assert swap["prefixRequires"] == next_local["prefixRequires"]
        assert swap["methods"] == 8 and swap["receive"]
        assert swap["forecast"] == "Market.Replay.Next.swap"
        assert swap["parent"] == "Market.Direct.execute" and swap["children"] == "World.Execution.run"
        assert swap["outcomes"] == ["declined", "unsupported", "exactReceiptAndSettlement"]
        for key, name, count in (("nextRoute", "route", 8), ("nextLiquidity", "liquidity", 2),
                                 ("nextQuote", "quote", 4)):
            prediction = participants[key]
            assert prediction["methods"] == count and not prediction["receive"]
            assert prediction["forecast"] == "Market.Replay.Next." + name
            assert prediction["outcomes"] == swap["outcomes"]
            assert prediction["prefixRequires"] == next_local["prefixRequires"]
        series = participants["nextSeries"]
        assert series["theorem"] == "Market.Replay.Next.Sequences"
        assert series["forecast"] == "Market.Replay.Next.series"
        assert series["methods"] == 34 and series["receive"] and not series["replayParent"]
        assert series["locals"] == "Market.Replay.Next.locals" and series["peers"] is None
        mixed = participants["nextMixed"]
        assert mixed["theorem"] == "Market.Replay.Next.Mixed"
        assert mixed["forecast"] == "Market.Replay.Next.mixed"
        assert mixed["methods"] == 34 and not mixed["replayParent"]
        assert mixed["peers"] == "World.Execution.run"
        assert series["outcomes"] == ["declined", "unsupported", "exactJournalAndSettlement"]
        trust = report["trust"]
        assert trust["policy"] == "native" and len(trust["additional"]) == 4
        assert report["suffixIndependence"]["theorem"] == "IR.GatedService.TailIndependent"
        assert any("Tail.Graph.all" in x["claim"] and "Market.StaticTail.sites" in x["claim"]
                   for x in trust["additional"])
        assert all(x["provider"] == "native_decide" for x in trust["additional"])
        assert any("Equivalence.accepts" in x["claim"] for x in trust["additional"])
        assert hence(work, "verify", *args) == report
        files = market.load(source, package)
        for name in market.IMAGES:
            assert files[name] == b"0x" + (market.ROOT / "backend" / f"market.{name}").read_bytes()
        print("Accepted three edited sources and reproduced both images", flush=True)

        # Bypass both compiler and package check. The standalone token and
        # market are unchanged. Only the linked uses of inputPrice differ.
        base = market.SOURCES[1]
        bad = {**files, **raw, base: divergent_transition(raw[base])}
        rejected(lambda: market.check(bad, model=True), "native_decide")
        for name in market.SOURCES:
            (source / name).write_bytes(bad[name])
        hence(work, "explain", source, "--engine", "market", reject=f"reference {base}")
        hence(work, "explain", source, "--engine", "market", "--trust", "native", reject="Different Exchange model")
        rejected(lambda: market.check({**files, "runtime.hex": b"0x00\n"}, model=True),
                 "Type mismatch")
        print("Lean rejected a divergent linked formula and a different runtime")


if __name__ == "__main__":
    main()
