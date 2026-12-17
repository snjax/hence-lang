"""Reprice the Exchange without hashing unchanged signatures again."""
import argparse
import subprocess

import market_impact as m


WIRE = "FormalEVM.Exchange.WireTable"
TABLE = "FormalEVM.Exchange.Table"


def graph():
    wire = m.dependencies((WIRE,))
    assert {"FormalEVM.Exchange.Code", "FormalEVM.IR.StaticABI",
            "FormalEVM.EVM.Keccak"} <= wire.keys()
    roots = m.consumers(m.market_fee.TEMPLATE)
    assert not roots & wire.keys()
    assert roots | {WIRE} <= m.dependencies((TABLE,)).keys()
    assert TABLE in m.dependencies(m.DEFAULT)
    print("Exchange router checks depend on the byte image and the ABI, independently of the fee.")


def bind(root, edit, valid):
    # Use exactly the linkage obligation emitted by the compiler. Only the
    # dispatcher is reusable with a new body. Body replay is still required.
    source = f"""import {TABLE}
open FormalEVM FormalEVM.Exchange
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
def candidate : Method → DSL.Method
  | .balanceOf => {{method .balanceOf with {edit}}}
  | m => method m
def bound := routerFor candidate (by intro m; cases m <;> rfl)
"""
    result = subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"],
                            input=source, text=True, cwd=root, capture_output=True)
    report = result.stdout + result.stderr
    if valid:
        assert not result.returncode, report
    else:
        assert result.returncode and "rfl" in report and "wireRow" in report, report


def reprice():
    with m.repriced((TABLE,), (998, 1000)) as root:
        built, elapsed = m.rebuild(root, (TABLE,))
        assert TABLE in built and WIRE not in built, built
        assert m.consumers(m.market_fee.TEMPLATE) <= built.keys(), built
        print(f"998/1000 rebuilt in {elapsed} ms. Built {built}.")
        bind(root, "result := .lit 0", True)
        bind(root, 'name := "holdings"', False)
        bind(root, "inputs := [.uint]", False)
        bind(root, "inputs := []", False)
        print("Reused the dispatcher for a changed body. Rejected name, type and arity edits.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", action="store_true")
    graph()
    if parser.parse_args().lake:
        reprice()
