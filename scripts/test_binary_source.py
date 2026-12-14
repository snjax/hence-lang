"""Regression tests for the byte parser. No pre-generated package is required."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import binary_source
import cell
import formula
import library
import verify


ONE = "contract Demo { external pure f(x: Nat, y: Nat) = x + y }"


class BinarySource(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        formula.WORK.mkdir(exist_ok=True)
        subprocess.run(["lake", "build", "FormalEVM.DSL.CellSource", "FormalEVM.IR.Formula",
                        "FormalEVM.DSL.Json", "FormalEVM.Proof.Deployment",
                        "FormalEVM.Proof.Substitution"], cwd=formula.ROOT, check=True)

    def setUp(self):
        tmp = TemporaryDirectory(dir=formula.WORK)
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)

    def test_grammar_and_binding(self):
        src = """contract Math {
  external pure weighted(lo: Nat, hi: Nat) = (lo + hi) / 2
  external pure order(lo: Nat, hi: Nat) = hi - lo - 30 * hi
  external pure ratio(lo: Nat, hi: Nat) = lo / hi * 3
}"""
        program = """import FormalEVM.DSL.BinarySource
open FormalEVM DSL

-- Unrelated command syntax cannot change a byte-indexed parse.
macro "contract" ident : command => Lean.Macro.throwError "unexpected syntax dispatch"
""" + binary_source.model(src) + """
example : target.methods.map (·.result) =
    [.div (.add (.arg 0) (.arg 1)) (.lit 2),
     .sub (.sub (.arg 1) (.arg 0)) (.mul (.lit 30) (.arg 1)),
     .mul (.div (.arg 0) (.arg 1)) (.lit 3)] := by decide +kernel

example : target.methods.map (·.name) = ["weighted", "order", "ratio"] := by decide +kernel
"""
        crlf = src.replace("\n", "\r\n")
        program += binary_source.model(crlf, "crlf") + """
example : crlf = target := by decide +kernel
example : True := by
  fail_if_success have changed : DSL.BinarySource.Translation crlf.sourceBytes target :=
    target.translated
  trivial
"""
        invalid = [
            "", "contract X {}", ONE + "\n" + ONE, ONE + "\n#check Nat", ONE + "}",
            ONE.replace("y:", "x:"), ONE.replace("y: Nat", "y: Nat, z: Nat"),
            ONE.replace("x + y", "x + z"), ONE.replace("x + y", "-x"),
            ONE.replace("x + y", "(x + y"), ONE.replace("x + y", "x /"),
            ONE.replace("x + y", "x=1"), ONE.replace("x + y", "x + 1y"),
            ONE.replace("x + y", "x --y"), ONE.replace("y:", "pure:"),
            ONE.replace("x + y", "x + y external pure f(x: Nat, y: Nat) = y"),
            ONE.replace("pure", "view"), ONE.replace("Nat", "address"),
            ONE + "\x00", ONE.replace("Demo", "Демо"),
        ]
        for body in invalid:
            raw = list(body.encode("utf-8"))
            program += (f"example : (BinarySource.parse {raw}).toOption.isSome = false := "
                        "by decide +kernel\n")
        path = self.folder / "Grammar.lean"
        path.write_text(program)
        try:
            formula.lean(path)
        except SystemExit as error:
            self.fail(str(error))

    def test_cells_bind_exactly_one_write(self):
        scalar = """contract Global {
          state count: Nat
          external view current() = count
          external submit(incr: Nat) {
            let sum = count + incr
            count = sum
            return sum
          }
        }"""
        account = """contract Wallet {
          entity Account(owner: address) { amount: Nat }
          external view deposited(holder: Account) = holder.amount
          external add(incr: Nat) {
            let caller = Account(msg.sender)
            let sum = caller.amount + incr
            require sum <= 2^256 - 1
            caller.amount = sum
            return sum
          }
        }"""
        program = """import FormalEVM.DSL.CellSource
open FormalEVM DSL
""" + binary_source.model(scalar, "scalar", "CellSource") + binary_source.model(
            account, "wallet", "CellSource") + """
example : Cell.Shape scalar "count" "current" "submit" (.add (.arg 0) (.arg 1)) false :=
  by decide +kernel
example : Account.Shape wallet "amount" "deposited" "add" (.add (.arg 0) (.arg 1)) true :=
  by decide +kernel
"""
        invalid = [scalar.replace("return sum", "return incr"),
                   scalar.replace("count = sum", ""),
                   scalar.replace("count = sum", "count = sum count = sum"),
                   scalar.replace("count + incr", "count + other"),
                   scalar.replace("incr", "count"),
                   account.replace("holder.amount", "caller.amount"),
                   account.replace("msg.sender", "tx.origin"),
                   account.replace("caller.amount =", "holder.amount ="),
                   account.replace("caller.amount +", "holder.amount +"),
                   account.replace("sum <=", "incr <="),
                   account.replace("sum <=", "sum < ="),
                   account.replace("2^256", "2^255"),
                   account.replace("incr", "caller"),
                   account.replace("return sum", "return caller.amount")]
        for body in invalid:
            program += (f"example : (CellSource.parse {list(body.encode())}).toOption.isSome = false "
                        ":= by decide +kernel\n")
        path = self.folder / "Cells.lean"
        path.write_text(program)
        try:
            formula.lean(path)
        except SystemExit as error:
            self.fail(str(error))

    def test_commands_are_data(self):
        marker = self.folder / "unexpected"
        bad = ONE + f'\n#eval IO.FS.writeFile "{marker}" "unexpected"\n'
        for compiler in [formula.checked, library.package, cell.checked]:
            with self.subTest(compiler=compiler):
                with self.assertRaisesRegex(SystemExit, "unexpected character"):
                    compiler(bad, self.folder)
                self.assertFalse(marker.exists())
                name = "Plan.lean" if compiler == cell.checked else "Proposal.lean"
                proposal = (self.folder / name).read_text()
                self.assertIn(str(list(bad.encode())), proposal)
                self.assertNotIn("#eval", proposal)
                self.assertNotIn(str(marker), proposal)
        files = {"Certificate.lean": "", "creation.hex": "00", "runtime.hex": "00",
                 "inline.hex": "00", "meter.json": json.dumps(dict.fromkeys([
                     "selector", "creationFrame", "successFrame", "revertFrame",
                     "creationIntrinsic", "deployment", "inlineGas", "inlinePeak"], 0))}
        with self.assertRaisesRegex(SystemExit, "Expected.lean:"):
            verify.check(bad, files, self.folder)
        expected = (self.folder / "Expected.lean").read_text()
        self.assertIn(str(list(bad.encode())), expected)
        self.assertNotIn(str(marker), expected)
        self.assertFalse(marker.exists())

    def test_header(self):
        for header in ("#eval 1\n" + ONE, ONE.replace("Demo", "Bad.Name"),
                       ONE.replace("Demo", "Demo /-"), ONE + " " * 4096):
            with self.assertRaises(ValueError):
                binary_source.name(header)


if __name__ == "__main__":
    unittest.main()
