"""Check the constructor and conservation against literal account book source."""
import subprocess
from tempfile import TemporaryDirectory
from pathlib import Path

import auto_trust
from check import check_axioms
import fixed_source
import lake_build

IMPORTS = ("Hence.DSL.Fixed.Property", "Hence.DSL.Fixed.BalanceRules")


def certificate(source):
    header = "".join(f"import {mod}\n" for mod in IMPORTS)
    claim = Path(__file__).with_name("BookSupply.lean.in").read_text()
    return header + fixed_source.declarations(source) + "\n" + claim


def prove(source, out):
    auto_trust.check_output(out, None)
    proof = certificate(source)
    lake_build.build(fixed_source.MODULE, *IMPORTS, stdout=subprocess.DEVNULL)
    with TemporaryDirectory(dir=lake_build.ROOT / ".lake") as folder:
        path = Path(folder) / "BookProof.lean"
        path.write_text(proof)
        proc = lake_build.run(lake_build.ROOT, "env", "lean", "--trust=0", str(path),
                              text=True, stdout=subprocess.PIPE)
    if proc.returncode:
        raise ValueError(proc.stdout)
    check_axioms(proc.stdout, ["SourceClaim.issuedSupply"])
    auto_trust.publish(out, proof, None)
    print("Proved for every valid constructor amount and every finite model history.")
    print("The sum of all balances and the supply both equal the initial amount.")
    print(proc.stdout, end="")
