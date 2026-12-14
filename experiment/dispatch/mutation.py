"""Require rejection of isolated one-byte changes by the actual Lean certificate."""
import json
import re
import subprocess
import tempfile
from pathlib import Path
from link import HERE, ROOT, hexstr, read, u16

code = read(HERE/"erc20.runtime.hex")
meta = json.loads((HERE/"erc20.json").read_text())
entry = next(e for e in meta["entries"] if e["signature"]=="balanceOf(address)")
guard = entry["guard"]
case = code.index(b'\x80\x63'+bytes.fromhex(entry["selector"][2:])+b'\x14\x61'+u16(guard)+b'\x57')
assert code[guard+6]==36 and code[guard+16]==160
spans = re.search(r'blocksFrom "dispatch/erc20.runtime.hex" "([^"]+)"',
                  (HERE/"Instances.lean").read_text())[1]
with tempfile.TemporaryDirectory(dir=ROOT/".work") as directory:
    path = Path(directory)
    src = ["import dispatch.Instances", "open Dispatch Dispatch.erc20",
           "set_option maxRecDepth 32000", "set_option maxHeartbeats 10000000"]
    expected = {}
    for tag,idx,test in [("selector",case+2,"validTable"),("destination",case+9,"validTable"),
                         ("size",guard+6,"validChecks"),("address",guard+16,"validChecks")]:
        bad = bytearray(code)
        bad[idx] ^= 1
        f = path/(tag+".hex")
        f.write_text(hexstr(bad))
        src.append(f'def bad_{tag} : Image := blocksFrom "{f}" "{spans}"')
        src.append(f'example : {test} bad_{tag} plan = false := by decide +kernel')
        src.append(f'example : {test} bad_{tag} plan = true := by decide +kernel')
        expected[len(src)] = tag
    lean = path/"Mutation.lean"
    lean.write_text("\n".join(src)+"\n")
    p = subprocess.run(["lean","-j2","-s","65536",str(lean)],text=True,stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    errors = re.findall(r'Mutation.lean:(\d+):\d+: error[^\n]*',p.stdout)
    if p.returncode!=1 or set(map(int,errors))!=set(expected) or 'sorry' in p.stdout:
        raise AssertionError(p.stdout)
    print("Lean rejected modified bytes:",", ".join(expected.values()))
