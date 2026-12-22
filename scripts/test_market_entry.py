"""Exercise the six-file partial verifier with a non-reference DSL source."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import verify_market_entry as entry
from test_market_boundaries import split_prices
from test_hence_market import edits

package = entry.package


def reject(action, reason):
    try:
        action()
    except (ValueError, SystemExit) as exc:
        if reason in str(exc):
            return
        raise
    raise AssertionError(f"accepted a case that should have failed with {reason}")


def main():
    with TemporaryDirectory() as tmp:
        source = Path(tmp) / "requested"
        source.mkdir()
        folder = Path(tmp) / "shipment"
        texts = edits(package.read(entry.replay.DEFAULT.parent, package.SOURCES))
        for name, text in texts.items():
            if name == "ExchangeActions.hence":
                text = split_prices(text.decode()).encode()
                text = (text.replace(b"addLiquidity", b"issueUnits").replace(b"removeLiquidity", b"redeemUnits")
                        .replace(b"tokenToTokenSwapInput", b"bridgeInput")
                        .replace(b"tokenToExchangeSwapOutput", b"remainingToken")
                        .replace(b"sold <= maxTokens && eth <= maxEth", b"eth < maxEth && sold <= maxTokens")
                        .replace(b"amount <= maxTokens && minted >= minLiquidity", b"minted > minLiquidity"))
            (source / name).write_bytes(text)
        report = entry.run(source, folder, export=True)
        assert report["scope"] == "market-linked-slices"
        assert report["suffixIndependence"]["theorem"] == "IR.GatedService.TailIndependent"
        coverage = report["coverage"]
        groups = coverage["checkedFields"]
        assert {field: len(names) for field, names in groups.items()} == {
            "views": 8, "updates": 4, "quotes.observed": 4, "swap": 9,
            "routedResult": 8, "liquidityRun.success": 2}
        assert "receive()" in groups["swap"]
        lp = {"issueUnits(uint256,uint256,uint256)", "redeemUnits(uint256,uint256,uint256,uint256)"}
        assert set(groups["liquidityRun.success"]) == lp
        assert coverage["checkedFailures"] == ["invalidABI", "nonpayableValue", "lockedEntry"]
        assert coverage["rollback"] == "completedFramesAndChildren"
        frame = coverage["frameAborts"]
        assert len(frame["signatures"]) == 35 and set(frame["signatures"]) == {
            sig for signatures in groups.values() for sig in signatures}
        assert frame["calldata"] == "arbitrary" and frame["lockedEntry"]
        assert frame["check"] == "IR.Auto.FrameAbort.probe" and frame["demand"] == "IR.Auto.FrameAbort.demand"
        assert frame["completeFor"] == "modeledExceptionalExits" and frame["fuel"] == "frame.gas+1"
        assert frame["exhausted"] == "inconclusive" and frame["symbolic"] == ["Coverage.Reached", "demandFails"]
        assert frame["proves"] == ["exactInstructionThresholdOrPermanentFault", "parentException",
                                    "zeroRemainingGas", "restoredJournal", "noNewObservation", "notFunded"]
        assert coverage["frameSupport"] == dict(
            signatures=frame["signatures"], calldata="arbitrary", check="IR.Auto.FrameSupport.inspect",
            theorem="Required.frameSupport", requires=["installedRuntime", "nonPrecompile"],
            fuel="frame.gas+1", exhausted="impossible",
            completed=["exactOutcome", "Coverage.Children"],
            missing=["differentCodeAddress", "reachedPrecompileOrUnsupportedInstruction", "noOutcome"])
        interactions = coverage["interactionFailures"]
        assert interactions["firstChildOnly"] == groups["quotes.observed"]
        assert interactions["signatures"] == (groups["swap"] + groups["routedResult"] +
                                               groups["liquidityRun.success"] + groups["quotes.observed"])
        assert len(interactions["signatures"]) == len(set(interactions["signatures"])) == 23
        assert "sourceFailure" in interactions["fundedWritableOrView"]
        assert interactions["exhausted"] == "inconclusive" and not interactions["parentResultAssumed"]
        assert interactions["symbolic"] == ["Coverage.Children", "Coverage.Reached", "rejectedCall"]
        assert interactions["check"] == "Market.Replay.rejectedCall"
        abort = interactions["callAbort"]
        assert abort["check"] == "IR.Auto.CallAbort.probe" and abort["bridge"] == "IR.Auto.CallAbort.inferred"
        assert abort["reasons"] == ["stackUnderflow", "insufficientGas", "staticValueTransfer"]
        assert abort["executable"] == ["supportedPrefix", "callException"]
        assert abort["symbolic"] == ["Coverage.Reached", "callException"]
        assert abort["proves"] == ["parentException", "zeroRemainingGas", "restoredJournal",
                                   "noNewObservation", "staticWriteOrBelowBudget"]
        child = interactions["handlerRejection"]
        assert child["check"] == "Market.Replay.childRejection"
        assert child["executable"] == ["supportedPrefix", "completedChild", "checkedHandler"]
        assert child["bridge"] == "ServiceLocalRefusal.Covers.returned"
        assert child["symbolic"] == ["Coverage.Reached", "enteredCall", "completedChild"]
        assert child["allHandlers"] == ["zeroStatus"] and child["word"] == ["shortReply"]
        assert child["boolean"] == ["shortReply", "loadedWordNotOne"]
        assert child["copiedWord"] == dict(offset=0, minimumWidth=32, minimumReply=32)
        assert "childAndDescendants" in child["proves"] and "exactRejectionGas" in child["proves"]
        local = interactions["localRefusal"]
        assert local["check"] == "Market.Replay.localRefusal"
        assert local["reasons"] == ["depth", "balance"]
        assert local["scan"]["opcodes"] == ["CALL", "STATICCALL"]
        assert local["scan"]["forbidden"] == ["DELEGATECALL"]
        assert local["scan"]["theorem"] == "Required.coveredCalls"
        assert local["scan"]["dynamic"] == []
        assert local["scan"]["bridge"] == "ServiceLocalRefusal.Covers.refused"
        assert local["handlerGas"] == dict(status=21, word=32, boolean="46 + expand(memory, 0, 32)")
        assert local["symbolic"] == ["Coverage.Reached", "refusedStep"]
        assert "noNewObservation" in local["proves"] and "exactRejectionGas" in local["proves"]
        rejected = interactions["rejected"]
        assert rejected["balanceOf"] == rejected["peerQuote"] == rejected["peer"]
        assert rejected["factory"] == rejected["balanceOf"] + ["dirtyAddress"]
        assert set(interactions["rejected"]["send"]) == {"revert", "exception"}
        assert set(interactions["rejected"]["peer"]) == {"revert", "exception", "empty", "short"}
        assert all(set(interactions["rejected"][key]) == set(interactions["rejected"]["peer"]) | {"false", "dirtyBool"}
                   for key in ("transfer", "transferFrom"))
        history = coverage["storageHistory"]
        assert history["scope"] == "admissibleSequences" and history["fromDeployment"]
        assert history["active"] == dict(
            inputs="ledgerBeforeCreateAndRequests", address="createSenderNonce",
            activation="constructorPostState", carries="fullReversibleJournal",
            parentResultAssumed=False, childResultAssumed=False, transactionFees=False,
            requires=["nonceBound", "nonPrecompile", "vacant", "deploymentGas", "directFrames",
                      "payableRequests", "validAmbient", "liveKeys", "separateKeys", "perFrameCoverage"],
            preflight=dict(theorem="verifyBatch", inputs="ledgerBeforeCreateAndRequests",
                           keys="derivedFromDecodedLPCalls", separation="distinctComputedSlots",
                           intermediate="boundedExecutionOnce", last="inputOrMachinePrefix",
                           exhausted="inconclusive", assumesReceipts=False),
            perFrameCoverage=dict(
                local=groups["views"] + groups["updates"],
                early=["lockedEntry", "invalidABI", "nonpayableValue"],
                preCall=dict(signatures=groups["swap"] + groups["routedResult"] + groups["liquidityRun.success"],
                             conditions=["static", "gasBelow115", "checkedPrefixRefusal"]),
                dynamic=dict(method="boundedMachinePrefix", fuel="verifierOnly",
                             stopAtLocalTail=True, exhausted="inconclusive"),
                tokenReadIfEntered=groups["quotes.observed"], tokenRequires=["nonPrecompile", "FrameSupport.localOnly"],
                externalScan=dict(check="IR.Auto.FrameSupport.accepts", entries=["pcZero", "everyJumpdest"],
                                  cuts=["STOP", "JUMP", "RETURN", "REVERT", "INVALID"],
                                  alternative="literalTargetsInClosedPrefix"),
                fallback=["checkedRuntimeTable", "reachedImagesListedOrEmpty", "noReachedPrecompile"]))
        assert history["execution"] == dict(
            inputs="framesWithoutReceipts", parentResultAssumed=False, orderedReceipts=True,
            carries="ownerPersistentStorage",
            requires=["deploymentGas", "installedDirectRuntime", "nonPrecompile", "validAmbient",
                      "liveKeys", "separateKeys", "completedChildIfLaunched"])
        assert history["journal"] == dict(
            inputs="initialJournalAndRequests", carries="fullReversibleJournal",
            orderedReceipts=True, parentResultAssumed=False, openings=["sameTransaction", "newTransaction"],
            credit="beforeEntry", rollback=["failed", "discarded"],
            requires=["deploymentGas", "initialCodeAndSlots", "nonPrecompile", "directFrames",
                      "payableRequests", "validAmbient", "liveKeys", "separateKeys",
                      "completedChildIfLaunched"], transactionFees=False)
        assert history["frames"] == ["kept", "discarded"] and history["rollback"] == ["failed", "discarded"]
        assert history["liquidityTransitions"] == groups["liquidityRun.success"]
        assert history["swapsPreservingStorage"] == groups["swap"] + groups["routedResult"]
        classified = history["classifiedReverts"]
        gated = groups["views"] + groups["updates"] + groups["swap"][:-1] + groups["routedResult"] + groups["liquidityRun.success"] + ["receive()"]
        snapshot = groups["quotes.observed"]
        assert classified["reentry"] == {"blocked": gated, "sameEntryLedger": snapshot}
        assert classified["signatures"] == gated + snapshot
        assert len(set(classified["signatures"])) == 35
        assert classified["calldata"] == "arbitrary"
        assert classified["requires"] == ["separateKeys"]
        assert classified["locked"] == "gateRefusal"
        assert classified["unlocked"] == "sourceFailureWithObservedCallTree"
        success = history["successfulCalls"]
        assert success["reentry"] == classified["reentry"]
        all_exits = history["allExitReentry"]
        assert all_exits["calldata"] == "arbitrary"
        assert all_exits["reentry"] == classified["reentry"]
        assert set(all_exits["signatures"]) == set(success["returnBytes"])
        assert len(all_exits["signatures"]) == 35
        assert all_exits["otherFrames"] == ["lockedEntry", "invalidABI", "nonpayableValue"]
        assert set(success["liquiditySettlement"]) == lp
        admitted = set(success["programAdmits"])
        assert len(success["programAdmits"]) == len(admitted) == 35
        assert lp <= admitted and "receive()" in admitted
        assert len(success["returnBytes"]) == 35 and set(success["returnBytes"]) == admitted
        assert coverage["initialPayment"] == {"comparison": ">=", "amount": 7000000001,
                                              "effectiveMinimum": 7000000001}
        assert coverage["liquidityRefusals"] == {
            "scope": "beforeFirstInteraction", "requires": "representedState",
            "sourceDemands": {"issueUnits(uint256,uint256,uint256)": 7,
                              "redeemUnits(uint256,uint256,uint256,uint256)": 5},
            "rollback": "meteredParentFrame"}
        guards = coverage["earlyRequirements"]
        assert set(guards) == set(groups["swap"] + groups["routedResult"] + groups["liquidityRun.success"])
        assert "arg[2] > block.timestamp" in guards["issueUnits(uint256,uint256,uint256)"]
        assert "arg[3] > block.timestamp" in guards["redeemUnits(uint256,uint256,uint256,uint256)"]
        assert guards["receive()"] == ["msg.value > 0"]
        assert "arg[1] >= block.timestamp" in guards["ethToTokenSwapInput(uint256,uint256)"]
        summary = coverage["earlySummary"]
        assert summary["entriesWithConditions"] == 13 and summary["conditionCount"] == 40
        assert set(summary["entriesWithoutConditions"]) == {name for name in guards if not guards[name]}
        assert len(summary["entriesWithoutConditions"]) == 6
        bounds = coverage["directPriceBounds"]
        assert set(bounds) == set(groups["swap"])
        denials = coverage["directRefusals"]
        assert set(denials["signatures"]) == set(bounds)
        assert denials["reasons"] == ["invalidReserveReply", "quoteFailure", "priceLimit"]
        assert denials["requires"] == "completedBalanceOf"
        assert denials["rollback"] == "meteredParentFrame"
        assert bounds["receive()"] == ">"
        for name, op in bounds.items():
            if name != "receive()":
                assert op == (">" if "Input" in name else "<") + ("" if "Transfer" in name else "=")
        assert not coverage["lifetime"] and not coverage["completeFailureCoverage"]
        assert coverage["sufficientGasForCalls"] and coverage["externalBehavior"] == "ABI"
        quote_gas = coverage["quoteFrameGas"]
        assert set(quote_gas["sufficient"]) == set(groups["quotes.observed"])
        assert not quote_gas["boundsConsumption"]
        assert quote_gas["outcomes"] == ["returnWord", "emptyRevert"]
        assert quote_gas["requires"] == [
            "matchingTokenSlot", "representableBalance", "completedChildIfLaunched"]
        assert all(0 < x < 2**64 for x in quote_gas["sufficient"].values())
        direct = coverage["directFrameGas"]
        assert set(direct["sufficient"]) == set(groups["swap"])
        assert not direct["boundsConsumption"] and direct["outcomes"] == ["return", "emptyRevert"]
        assert direct["requires"] == ["nonPrecompile", "completedChildIfLaunched", "writableFrame", "ownerCode",
                                     "matchingTokenSlot", "representableBalance", "valueCredited"]
        assert all(0 < x < 2**64 for x in direct["sufficient"].values())
        routed_gas = coverage["routedFrameGas"]
        assert set(routed_gas["sufficient"]) == set(groups["routedResult"])
        assert not routed_gas["boundsConsumption"] and routed_gas["outcomes"] == ["return", "emptyRevert"]
        assert routed_gas["requires"] == ["nonPrecompile", "completedChildIfLaunched", "writableFrame", "ownerCode",
                                          "matchingTokenSlot", "representableBalance", "matchingFactorySlotIfUsed"]
        assert all(0 < x < 2**64 for x in routed_gas["sufficient"].values())
        lp_gas = coverage["liquidityFrameGas"]
        assert set(lp_gas["sufficient"]) == set(groups["liquidityRun.success"])
        assert not lp_gas["boundsConsumption"] and lp_gas["outcomes"] == ["return", "emptyRevert"]
        assert lp_gas["requires"] == ["nonPrecompile", "completedChildIfLaunched", "writableFrame", "representedState",
                                      "validState", "representableBalance", "valueCredited"]
        assert all(0 < x < 2**64 for x in lp_gas["sufficient"].values())
        funded = history["funded"]
        assert funded["calldata"] == "arbitrary" and not funded["boundsConsumption"]
        assert funded["lockedEntry"] == 120 and 120 < funded["invalidABIOrNonpayableValue"] < 2**64
        assert funded["requires"] == ["admissibleSequence", "separateKeys"]
        assert funded["outcomes"] == ["sourceReturn", "sourceRevert", "gateRefusal"]
        assert funded["admitted"] == (coverage["localFrameGasCaps"] | quote_gas["sufficient"]
                                      | direct["sufficient"] | routed_gas["sufficient"] | lp_gas["sufficient"])
        assert set(funded["staticAdmitted"]) == set(groups["views"] + snapshot)
        assert "receive()" not in funded["staticAdmitted"]
        trust = report["trust"]
        assert trust["policy"] == "native" and trust["theorem"] == "Hence.Request.delivered"
        assert all(item["provider"] == "native_decide" for item in trust["additional"])
        names = {item["name"].split(".")[2] for item in trust["additional"]}
        assert {"prices", "quoteRoute0", "quoteRoute1", "quoteRoute2", "quoteRoute3"} <= names
        assert {"payout", "payEth", "routed", "peerTests1_block0", "hop7_jump"} <= names
        assert {"seed", "seedStart", "seedWrites", "peerQuote", "factoryLookup", "routedLimit0_block0", "routedLimit1_block0", "reserveHop_bytes"} <= names
        assert {"priceInputs", "priceLimits", "direct", "reserves", "trade0_block0", "trade7_block1", "receiveGuard_block0"} <= names
        assert set(report["sha256"]) == package.FILES
        files = package.load(source, folder)
        assert {"routedPrice", "peerPayment", "completion", "stages", "lpPrice", "pairKernel",
                "liquidityLogs", "lpSource", "liquidityEntryPaths", "liquidityPay"} <= names
        expected, binding = entry.request(files, report["intrinsic"], report["deployment"])
        assert "import Hence.Market.StateHistory" in expected
        assert "frameSupport : IR.Auto.FrameSupport.Covers body" in expected
        assert "IR.GatedService.TailIndependent body p" in expected
        assert "Candidate.dispatch.staticTails Candidate.suffixCheck" in binding
        assert "suffixCheck" in names
        assert "IR.Auto.FrameSupport.covers Candidate.stages.opcodes" in binding
        assert "interactionFailures : ∀ {p}" in expected and "w.interactionFailures raw body p" in expected
        assert "Candidate.stages.verify.interactionFailures" in binding
        assert "IR.Auto.ServiceLocalRefusal.Covers body reject" in expected
        assert "Candidate.stages.verify.coveredCalls Candidate.imageChecks.2" in binding
        assert "w.frameAborts raw body p" in expected and "Candidate.stages.verify.frameAborts" in binding
        assert "w.callAborts raw body p" in expected and "Candidate.stages.verify.callAborts" in binding
        assert "w.childRejections raw body p" in expected and "Candidate.stages.verify.childRejections Candidate.imageChecks.2" in binding
        assert "w.localRefusals raw body p" in expected and "Candidate.stages.verify.localRefusals Candidate.imageChecks.2" in binding
        assert "Market.Replay.NetworkCertified shares base actions boot body" in expected and "Candidate" not in expected
        assert "delivered.networks" in binding and "Market.Replay.Deployments" in binding
        assert coverage["networks"]["theorem"] == "Market.Replay.Deployments"
        assert coverage["networks"]["pools"] == dict(
            check="Market.Replay.poolKeys", failure="Market.Replay.PoolConflict",
            result="ServiceRoots.Checks.Projected")
        assert coverage["networks"]["tokens"] == dict(
            check="TokenPeers.separate", failure="Market.Replay.TokenConflict", result="TokenPeers.Accounted")
        assert "theorem checkedNetworks : Market.Replay.CheckedDeployments" in binding
        assert coverage["networks"]["admission"] == dict(
            theorem="Market.Replay.CheckedDeployments", deployment="coverage.networks.funded",
            check="ServiceRoots.admission", assumesReceipts=False, freeClosed="Coverage.Direct",
            dynamic="Coverage.Probe", fuel="frame.gas + 1", reachedPrecompile="reject")
        assert "Candidate.stages.verify.deliver Candidate.sources" in binding
        assert "delivered.toRequired.fundedHistory src" in binding and "Candidate.stages.verify.fundedHistory" in binding
        assert "delivered.verified src" in binding and "Candidate.stages.verify.verified" in binding
        assert "delivered.executes src" in binding and "Candidate.stages.verify.execution" in binding
        assert "Candidate.stages.verify.journal" in binding and "w.journal raw boot body" in expected
        assert "Candidate.stages.verify.active" in binding and "w.active raw boot body" in expected
        assert "Coverage.run_total Candidate.stages.opcodes" in binding
        assert "w.roleBudget Candidate.raw body" in binding
        assert "DSL.Exchange.Full.dependencies shares base" in expected
        assert "sources" in names
        abi = json.loads(files["abi.json"])
        methods = {row["name"] for row in abi if row["type"] == "function"}
        assert len(methods) == 34 and {"issueUnits", "redeemUnits"} <= methods
        assert methods.isdisjoint({"addLiquidity", "removeLiquidity"})
        # Replacing an endpoint by a duplicate keeps the total method
        # count. It must still fail against the independent ABI.
        audit = entry.MarketAudit()
        audit.all_exits = list(all_exits["signatures"])
        audit.rows = [(sig, field) for field, names in groups.items()
                      for sig in names if sig != "receive()"]
        audit.classified = [gated.copy(), snapshot.copy()]
        audit.frame_gas = list(funded["admitted"].items())
        audit.reads = funded["staticAdmitted"].copy()
        audit.locked = funded["lockedEntry"]
        audit.refusal = funded["invalidABIOrNonpayableValue"]
        audit.guards = list(guards.items())
        audit.prices = [(name, [op[0] == ">", len(op) == 1]) for name, op in bounds.items()]
        audit.lp = list(coverage["liquidityRefusals"]["sourceDemands"].items())
        routes = coverage["routedGuardFailures"]["bySignature"]
        # Names do not determine which methods consult a registry.
        renamed = "bridgeInput(uint256,uint256,uint256,uint256,address)"
        assert routes[renamed]["stage"] == "afterFactory"
        lookups = coverage["routedGuardFailures"]["factoryRefusals"]["signatures"]
        assert len(lookups) == 4 and renamed in lookups
        assert set(lookups) == {sig for sig, row in routes.items() if row["stage"] == "afterFactory"}
        reads = coverage["routedGuardFailures"]["firstPriceReadRefusals"]["bySignature"]
        assert reads[renamed] == "balanceOf"
        assert reads["remainingToken(uint256,uint256,uint256,uint256,address)"] == "getEthToTokenOutputPrice"
        second = coverage["routedGuardFailures"]["secondPriceReadRefusals"]
        assert len(second["bySignature"]) == 4
        assert second["bySignature"] == {
            name: "balanceOf" for name, first in reads.items() if first == "getEthToTokenOutputPrice"}
        assert "remainingToken(uint256,uint256,uint256,uint256,address)" in second["bySignature"]
        prices = coverage["routedGuardFailures"]["priceFailures"]["bySignature"]
        assert prices == {name: "input" if first == "balanceOf" else "output" for name, first in reads.items()}
        reverts = coverage["routedGuardFailures"]["completedReverts"]
        assert len(reverts["signatures"]) == 8 and set(reverts["signatures"]) == set(routes)
        assert reverts["requires"] == ["admittedUnlockedWritableFrame", "matchingStorage"]
        assert "observedCallTree" in reverts["proves"]
        charged = coverage["routedGuardFailures"]["collectionFailures"]["bySignature"]
        assert charged == dict.fromkeys(routes, "transferFrom")
        peers = coverage["routedGuardFailures"]["peerPaymentFailures"]["bySignature"]
        assert peers == {name: "ethToTokenTransferInput" if first == "balanceOf" else "ethToTokenTransferOutput"
                         for name, first in reads.items()}
        limits = coverage["routedGuardFailures"]["priceLimitFailures"]["bySignature"]
        assert limits == {name: ["price >= arg[2]"] if first == "balanceOf"
                          else ["peerQuote < arg[2]", "price <= arg[1]"] for name, first in reads.items()}
        audit.routes = [(name, (row["stage"] == "afterFactory",
                                (reads[name] == "balanceOf", (row["conditions"], limits[name]))))
                        for name, row in routes.items()]
        audit.routes.append(audit.routes[0])
        reject(lambda: audit.coverage(abi), "routed guard coverage differs")
        audit.routes.pop()
        audit.lp.append(audit.lp[0])
        reject(lambda: audit.coverage(abi), "LP refusals differ")
        audit.lp.pop()
        audit.floor = (True, (7000000001, 7000000001))
        reject(lambda: audit.coverage(abi), "initial payment differs")
        audit.floor = (False, (7000000001, 7000000001))
        assert audit.coverage(abi) == coverage
        for role in groups.values():
            i = next(i for i, (name, _) in enumerate(audit.frame_gas) if name in role)
            keep = audit.frame_gas[i]
            audit.frame_gas[i] = audit.frame_gas[i-1]
            reject(lambda: audit.coverage(abi), "gas coverage differs")
            for value in (True, 0, 2**64):
                audit.frame_gas[i] = (keep[0], value)
                reject(lambda: audit.coverage(abi), "Invalid Market frame budget")
            audit.frame_gas[i] = keep
        for field in ("locked", "refusal"):
            keep = getattr(audit, field)
            setattr(audit, field, False)
            reject(lambda: audit.coverage(abi), "Invalid Market frame budget")
            setattr(audit, field, keep)
        audit.reads[0] = "receive()"
        reject(lambda: audit.coverage(abi), "static gas coverage differs")
        audit.reads = funded["staticAdmitted"].copy()
        # A covered selector cannot be replaced by a different valid ABI entry.
        # Swapping two protection policies is invalid even with the same selector set.
        audit.classified[0][0], audit.classified[1][0] = snapshot[0], gated[0]
        reject(lambda: audit.coverage(abi), "REVERT classifier differs")
        audit.classified[0][0], audit.classified[1][0] = groups["swap"][0], snapshot[0]
        reject(lambda: audit.coverage(abi), "REVERT classifier differs")
        audit.classified = [gated.copy(), snapshot.copy()]
        audit.classified[0].remove(groups["liquidityRun.success"][0])
        reject(lambda: audit.coverage(abi), "REVERT classifier differs")
        audit.classified = [gated.copy(), snapshot.copy()]
        first = audit.all_exits[0]
        for change in (audit.all_exits[1], "missing()"):
            audit.all_exits[0] = change
            reject(lambda: audit.coverage(abi), "all-exit coverage differs")
        audit.all_exits[0] = first
        # A new role must not silently inherit program admission.
        i = audit.rows.index((groups["views"][0], "views"))
        audit.rows[i] = (groups["views"][0], "other")
        reject(lambda: audit.coverage(abi), "success coverage differs")
        audit.rows[i] = (groups["views"][0], "views")
        audit.prices.append(audit.prices[0])
        reject(lambda: audit.coverage(abi), "direct price coverage differs")
        audit.prices.pop()
        audit.guards = [(name, gs * 2) for name, gs in guards.items()]
        assert audit.coverage(abi)["earlySummary"] == summary
        audit.guards = list(guards.items())
        audit.guards[0] = audit.guards[1]
        reject(lambda: audit.coverage(abi), "guard coverage differs")
        audit.guards = list(guards.items())
        audit.rows[0] = audit.rows[1]
        reject(lambda: audit.coverage(abi), "roles differ")
        assert entry.run(source, folder) == report
        print("Verified the modified six-file Market package twice", flush=True)

        reject(lambda: package.load(entry.replay.DEFAULT.parent, folder), "Requested source differs")
        proof = folder / "Certificate.lean"
        proof.write_text("invalid")
        reject(lambda: package.load(source, folder), "Unexpected package contents")
        proof.unlink()
        for name in package.IMAGES:
            data = files[name]
            byte = bytes.fromhex(data[-3:-1].decode("ascii"))[0] ^ 1
            broken = data[:-3] + f"{byte:02x}\n".encode("ascii")
            reject(lambda: entry.regenerate({**files, name: broken}, export=False),
                   "images differ from recompilation")

        changed = {**files, "abi.json": b"[]"}
        reject(lambda: entry.certify(changed), "ABI differs from the independent specification")
        print("Rejected different sources, a proof in the shipment, both byte changes and another ABI")


if __name__ == "__main__":
    main()
