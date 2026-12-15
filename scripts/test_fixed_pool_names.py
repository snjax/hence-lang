"""Check that public Fixed names never shadow ThreePool assembler symbols."""
from dataclasses import replace
import json
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import bucket, fixed, generate, three_pool as pool


def renamed_getters():
    mapping = {"fee": "reply", "owner": "reject", "admin_fee": "getD"}
    getters = pool.getters()
    rows = tuple(replace(r, name=mapping.get(r.name, r.name)) for r in getters.rows)
    decls = {mapping.get(n, n): mapping.get(n, n) + signature[len(n):]
             for n, signature in pool._declarations().items()}
    # Ask the same Lean catalogue exporter to recompute selectors and router order.
    clauses = "".join(f'| "{n}" => "{alias}"\n' for n, alias in mapping.items())
    source = "import FormalEVM.DSL.ThreePool.Contract\n" + fixed.DRIVER.read_text() + f"""
def renameGetter : String → String
{clauses}| s => s
#eval show IO Unit from do
  let a := FormalEVM.DSL.ThreePool.abi
  let methods := a.methods.map fun h => {{ h with name := renameGetter h.name }}
  ({{ a with methods }}).catalogue
"""
    methods, events = fixed.catalogue(json.loads(fixed._lake("env", "lean", "--stdin", source=source)))
    with (patch.object(pool, "catalogue", return_value=(methods, events)),
          patch.object(pool, "getters", return_value=replace(getters, rows=rows)),
          patch.object(pool, "_declarations", return_value=decls)):
        code, labels, _ = pool.runtime()
        files = pool.artifacts()
    for old, alias in mapping.items():
        tag = methods[alias][0]
        branch = bucket.branch(tag, 0)[:8]
        pos = code.index(branch) + len(branch)
        landing = int.from_bytes(code[pos:pos+2], "big")
        pc = landing + (8 if tag % 256 == 0 else 0)
        assert pc != labels[alias]
        assert f"⟨0x{tag:08x}, {pc}⟩" in files["Table"]
        assert decls[alias] in files["SignatureTags"]
        body = generate.push(getters.scalars[old]) + b"\x54" + generate.push(labels["reply"]) + b"\x56"
        assert code.startswith(b"\x5b\x50\x34" + generate.push(labels["reject"]) + b"\x57" + body, pc)


def reordered_plans():
    """The physical layout and every hint are stable under plan permutations."""
    series = pool.series()
    amp = pool.amplification()
    original = pool.artifacts()
    with (patch.object(pool, "series", return_value=replace(series, rows=series.rows[::-1])),
          patch.object(pool, "amplification", return_value=dict(amp, uses=amp["uses"][::-1]))):
        assert pool.artifacts() == original

    # Preserve names, selectors and counts while removing a required role.
    malformed = tuple(replace(r, pays=False) for r in series.rows)
    straight = [(row, None) for row, _ in amp["uses"]]
    for loader, variant in (("series", replace(series, rows=malformed)),
                            ("amplification", dict(amp, uses=straight))):
        with patch.object(pool, loader, return_value=variant):
            try:
                pool.runtime()
            except ValueError as e:
                assert "replay" in str(e), str(e)
            else:
                raise AssertionError(f"ambiguous {loader} plan accepted")


@pool._plans.compile
def main():
    renamed_getters()
    reordered_plans()
    print("Fixed pool: name collisions, reordered plans and missing replay roles checked")


if __name__ == "__main__":
    main()
