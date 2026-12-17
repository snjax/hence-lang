"""Check unknown balance and issuance deltas against compound conservation laws."""
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_views as views
from test_fixed_token import SOURCE, chain, exercise


def examples():
    # Neither supply component changes during transfers. Infer the credit
    # for direct transfers and the debit for delegated transfers.
    notes = (SOURCE.read_text().replace("Token", "Notes")
             .replace("state supply : Nat", "state issued, retired : Nat")
             .replace("invariant sumsTo s.balances s.supply",
                      "invariant s.retired ≤ s.issued ∧ sumsTo s.balances (s.issued - s.retired)")
             .replace("supply := initial", "issued := initial").replace("=> s.supply", "=> s.issued"))
    yield "Notes", notes, (notes.replace("balances[dst] += n", "balances[dst] = ?", 1)
                            .replace("balances[owner] -= n", "balances[owner] = ?"))

    # Opening units stay fixed. Only the outstanding newly issued units
    # can change in the sum, including when the total is inferred.
    fund = (SOURCE.with_name("AssetVault.lean").read_text().replace("AssetVault", "Fund")
            .replace("state total : Nat", "state opening, total : Nat")
            .replace("sumsTo s.balances s.total", "sumsTo s.balances (s.opening + s.total)")
            .replace("constructor(asset : address) => return { token := asset }",
                     "constructor(asset : address, n : uint256) =>\n"
                     "    return { token := asset, opening := n, balances := singleBalance msg.sender n }")
            .replace("view totalSupply()", "view outstanding()"))
    yield "Fund", fund, (fund.replace("total += n", "total = ?")
                         .replace("balances[msg.sender] -= n", "balances[msg.sender] = ?"))


def refusals():
    missing = "expected one matching invariant"
    nonlinear = "expected one changed additive supply term or a fixed total"
    transfer = "credits[msg.sender] -= n, credits[to] = ?"
    retire = "credits[msg.sender] -= n, issued = ?"
    # Naturals truncate subtraction. A zero total does not determine issued.
    cases = [
        ("s.cap = 0 ∨ sumsTo s.credits s.issued", transfer, missing),
        ("sumsTo s.credits s.issued ∧ sumsTo s.credits s.cap", transfer, missing),
        ("sumsTo s.credits (s.issued - s.cap)", retire, nonlinear),
        ("sumsTo s.credits (s.issued + s.issued)", retire, nonlinear),
        ("sumsTo s.credits (s.issued * 2)", retire, nonlinear),
        ("sumsTo s.credits (s.issued + s.cap)", retire + ", cap += n", nonlinear),
        ("sumsTo s.credits (s.issued + s.cap)", transfer + ", cap -= n", "ambiguous balance change"),
    ]
    source = "import FormalEVM.DSL.Fixed.Balances\nopen FormalEVM DSL.Fixed DSL.Fixed.Concise\n"
    for i, (law, writes, _) in enumerate(cases):
        source += f"""
contract Invalid{i} (s, msg) {{
  state credits : Nat[address]
  state issued, cap : Nat
  invariant {law}
  external change(to : address, n : uint256) =>
    update s {{ {writes} }}
}}
"""
    try:
        views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)
    except RuntimeError as error:
        reasons = [line.split("error: ", 1)[1] for line in str(error).splitlines() if "error: " in line]
        assert len(reasons) == len(cases) and all(
            reason.startswith(case[2]) for reason, case in zip(reasons, cases)), error
    else:
        raise AssertionError("accepted an ambiguous or unsupported conservation rule")


def check(root):
    for name, explicit, inferred in examples():
        assert inferred.count("= ?") == 2
        path, package = root / (name + ".lean"), root / name
        path.write_text(inferred)
        views.run("build", path, package, "native")
        path.write_text(explicit)
        plain = views.generate_package("build", path, None, "native", explicit)
        for item in ("abi.json", "creation.hex", "runtime.hex"):
            assert (package / item).read_text() == plain[item], (name, item)
        if name == "Notes":
            # Includes max supply, funded and insolvent self-transfers,
            # zero value, finite allowance on self-transfer and rollback.
            with chain.anvil() as rpc:
                exercise(rpc, package)
    refusals()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    with TemporaryDirectory() as tmp:
        check(Path(tmp))
    print("Compound conservation checked for transfers, issuance and redemption")
