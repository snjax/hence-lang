"""Replay gas for a linked ThreePool with cold, warm and duplicate entries."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from test_hence_replay import POOL, THREE, hence


def main(package):
    with TemporaryDirectory() as tmp:
        report = hence(Path(tmp), "verify", THREE, package.resolve(), "--engine", "three-pool-linked",
                     "--trust", "native", "--replay", POOL / "access")
    replay = report["replay"]
    assert (replay["transactions"], replay["nested"], replay["gasUsed"]) == (64, 47, 6143985)
    assert replay["journals"]["contracts"] == ["pool", "lp", "coin0", "coin1", "coin2"]
    assert replay["journals"]["selectors"] == "all"
    assert replay["journals"]["inputs"]["selectedNetwork"]["theorem"] == "JournalReplay.SelectedNetwork"
    domain = replay["journals"]["inputs"]["closedHistories"]
    assert domain["theorem"] == "JournalReplay.Participants.Closed"
    assert domain["excludes"] == ["pool as direct LP sender after handoff"]
    assert domain["solvency"] == dict(
        check="ServiceReplay.Budget.check", source="balances after activation",
        reserve="sum of value + gas limit * gas price per sender",
        credits="no future income or refunds")
    assert domain["appliesToInputs"] and domain["pairs"] == len(domain["addresses"])**2
    assert domain["cellsPerCoin"] == domain["pairs"] + len(domain["addresses"])
    ordinary = replay["journals"]["inputs"]["ordinaryHistories"]
    assert ordinary["policy"] == "ordinary" and ordinary["appliesToInputs"]
    assert ordinary["addresses"] == domain["addresses"] and ordinary["solvency"] == domain["solvency"]
    assert not ordinary["requiresSetup"] and not ordinary["guaranteesSuccess"]
    frames = replay["journals"]["inputs"]["participantFrames"]
    assert frames["theorem"] == "JournalReplay.ParticipantFrames"
    assert frames["addressArguments"] == ["sender", "self"] and frames["includesReverts"]
    stable = replay["journals"]["inputs"]["stableRole"]
    assert stable["theorem"] == "JournalReplay.StableRole" and stable["confirmedInTrace"]
    assert stable["excluded"] == "pool as top-level sender to LP"
    full = replay["journals"]["inputs"]["afterSetup"]
    assert full["theorem"] == "JournalReplay.AfterSetup" and full["appliesToInputs"] is True
    joint = replay["journals"]["inputs"]["jointHistory"]
    assert joint["theorem"] == "JournalReplay.JointHistory"
    assert joint["onlyAt"] == {"target": "lp", "method": "set_name", "issuer": "different from pool"}
    assert joint["coins"] == "Accounted or TokenConflict"
    assert joint["lp"] == "AuthoredHistory or allowance collision"
    assert report["trust"]["sourceProofSHA256"] == replay["certificateSHA256"]
    print("Verified 64 ThreePool receipts including access-list fees, 47 children and 6143985 gas")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
