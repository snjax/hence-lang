"""Reconstruct layouts independently and ask Lean to reject faulty decoders."""
import subprocess
import sys

import auto_entry
import lake_build
from verify_market import ROOT, literal

sys.path.insert(0, str(ROOT))
from backend.atomic_factory import build, _selectors


def proof(code, names):
    ids = _selectors(*names)
    sites, entry = auto_entry.factory(code, *ids[:2])
    pc, paid = sites["lookup"]
    fee = paid + auto_entry.read_fee(code, pc)
    cfg = ','.join(f'"{x}"' for x in names)
    return f"""
def cfg : DSL.AtomicFactory.Config := ⟨{cfg}⟩
{literal("codeFactory", "EVM.Bytes", code)}
{entry.replace("net.cfg", "cfg")}
example : Rejects cfg codeFactory := dispatch.rejects
example : Lookup cfg codeFactory {fee} :=
  dispatch.lookup (by native_decide) (by native_decide)
"""


def check(source, expected=None):
    result = lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin", text=True,
                            input="""import Lean
import FormalEVM.IR.Auto.FactoryEntry
namespace FormalEVM.Request
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
""" + source, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if expected is None:
        if result.returncode or 'sorry' in result.stdout:
            raise AssertionError(result.stdout[:1500])
    elif result.returncode != 1 or expected not in result.stdout:
        raise AssertionError(result.stdout[:1500])


def replace_once(code, pattern, replacement):
    old, new = bytes.fromhex(pattern), bytes.fromhex(replacement)
    assert code.count(old) == 1 and len(old) == len(new)
    return code.replace(old, new)


def main():
    lake_build.build("FormalEVM.IR.Auto.FactoryEntry")
    names = ("getExchange", "createExchange", "setup")
    alt = ("findPool", "openPool", "initialize")
    code = build(b"\x00")[1]
    # Independent ABI and PUSH2 for the template size.
    setup = _selectors(*alt)[2].to_bytes(4, 'big')
    child = b"\x63" + setup + bytes.fromhex("5b5f5ffd") + bytes(300)
    other = build(child, lookup=alt[0], create=alt[1], setup=alt[2], compact=True)[1]
    check(proof(code, names))
    check(proof(other, alt))
    # Regenerate ALL layout facts from each bad image, retaining the good DSL.
    for old, new in (("60243610", "60233610"),      # 35 bytes accepted
                     ("6306f2bf62", "6306f2bf63"),  # wrong view selector
                     ("631648f38e", "631648f38f")): # unlisted state-changing selector
        check(proof(replace_once(code, old, new), names), "`grind` failed")
    check(proof(replace_once(code, "5f5260205ff3", "5f52601f5ff3"), names),
          "native_decide")
    print("Verified two ABI layouts and rejected short input, two selector changes and a short reply")


if __name__ == "__main__":
    main()
