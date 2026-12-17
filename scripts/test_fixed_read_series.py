"""Check the linked bytecode of multiread views, including altered producer output."""
from dataclasses import replace
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from fixed_fixture import fixed_builds
from test_fixed_remote import BASE, reject_candidate
from test_fixed_remote_math import certified_reads
from backend import fixed_formula, fixed_prefix, fixed_remote


def swapped_targets(folder):
    """A shared helper must still implement each entry's exact read order."""
    discover = fixed_prefix.discover

    def reversed_slots(*args):
        prefixes, savings = discover(*args)
        prefix, = prefixes
        assert prefix.count == 2
        return (replace(prefix, order=prefix.order[::-1]),), savings

    with patch.object(fixed_prefix, "discover", reversed_slots):
        reject_candidate(BASE / "QuotedMarket.lean", folder / "badTargets", index=0)


def wrong_formula(folder):
    # A changed constant preserves the stack shape and every ABI. A new
    # lift must still prove the checked expression at both continuations.
    discover = fixed_formula.discover

    def change(*args, **kwargs):
        plans, savings = discover(*args, **kwargs)
        pair, = plans
        assert pair.formula and "997 " in pair.formula.body
        # The compact schedule removes two DUP instructions on either path.
        credit = 6 if pair.formula.retired else 0
        assert savings == {"quoteX": -21 + credit, "quoteY": -21 + credit,
                           "sellX": -33 + credit, "sellY": -33 + credit}
        body = pair.formula.body.replace("997 ", "996 ")
        return (replace(pair, formula=replace(pair.formula, body=body)),), savings

    with patch.object(fixed_formula, "discover", change):
        reject_candidate(BASE / "QuotedMarket.lean", folder / "badFormula", index=0)


def reserves(folder):
    source = BASE / "ReserveQuotes.lean"
    reads = certified_reads(source, folder)
    assert [row["name"] for row in reads] == ["sellX", "sellY"]
    assert [s["target"] for s in fixed_remote.steps(reads)] == [0, 1, 1, 0]
    assert all(s["method"] == "balanceOf" and s["args"] == ["self"]
               for s in fixed_remote.steps(reads))
    for row in reads:
        second, = row["following"]
        assert second["before"] == [["lt", ["lit", 0], ["temp", 0]]]
        assert row["result"] == ["temp", 6]
    if os.getenv("FIXED_ANVIL") == "1":
        from allowance_fixture import chain
        from test_reserve_quotes_evm import exercise
        with chain.anvil() as rpc:
            exercise(rpc, folder / source.stem)
    # This still typechecks and has the same ABI and guards. The regenerated
    # runtime addresses the wrong token only on the second call of sellX.
    first, _ = fixed_remote.plans(reads)
    step, = first["following"]
    reject_candidate(source, folder / "sameReserve", index=0,
                     following=[step | {"target": first["target"]}])


def preview(folder):
    source = BASE / "VaultPreview.lean"
    row, = certified_reads(source, folder)
    assert [(s["method"], s["args"]) for s in fixed_remote.steps([row])] == [
        ("balanceOf", ["arg0"]), ("convertToAssets", ["temp1"]), ("totalAssets", [])]
    assert row["following"][0]["before"] == [["sub", ["temp", 0], ["arg", 1]]]
    assert row["result"] == ["temp", 2]
    if os.getenv("FIXED_ANVIL") == "1":
        from allowance_fixture import chain
        from test_vault_preview_evm import exercise
        with chain.anvil() as rpc:
            exercise(rpc, folder / source.stem)
    # Send the original number of shares instead of the remaining shares.
    plan, = fixed_remote.plans([row])
    convert, total = plan["following"]
    reject_candidate(source, folder / "wrongShares", index=0,
                     following=[convert | {"args": ["temp0"]}, total])

    # Move a checked computation before the very first request as well.
    changed = folder / "AdjustedPreview.lean"
    text = source.read_text().replace("VaultPreview", changed.stem).replace("owner : address, ", "")
    changed.write_text(text.replace("let shares ← readFrom s.vault Vault.balanceOf(owner)",
                                   "let shares ← checked (redeemed * 2)"))
    row, = certified_reads(changed, folder)
    assert row["before"] == [["mul", ["arg", 0], ["lit", 2]],
                             ["sub", ["temp", 0], ["arg", 0]]]
    assert row["args"] == ["temp1"] and row["result"] == ["temp", 2]


if __name__ == "__main__":
    with fixed_builds(), TemporaryDirectory() as tmp:
        reserves(Path(tmp))
        preview(Path(tmp))
        swapped_targets(Path(tmp))
        wrong_formula(Path(tmp))
