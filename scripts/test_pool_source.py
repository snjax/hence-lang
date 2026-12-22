"""Exercise each full pool translation directly in the kernel, bypassing CLI preflight."""
from pathlib import Path
from tempfile import TemporaryDirectory

import link_proof as lp


def main():
    variants = {
        "V1": (b"997 * dx", b"998 * dx"),
        "Liquidity": (b"shares - 1", b"shares - 2"),
        "Stable": (b"fee * 2500", b"fee * 2501"),
    }
    imports = ["Hence.DSL.PoolSource", *("Hence.DSL.Examples." + k for k in variants)]
    lp.run(lp.ROOT, "build", *imports)
    lp.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=lp.WORK) as folder:
        for name, (before, after) in variants.items():
            source = (lp.ROOT / f"examples/pools/projects/Full{name}.hence").read_bytes()
            if before not in source:
                raise ValueError(f"missing mutation site for {name}")
            # Only closed names and arrays of naturals enter Lean. Verifying
            # the AST of an edited source does not require writing EVM code.
            module = Path(folder) / (name + ".lean")
            module.write_text(f"""import Hence.DSL.PoolSource
import Hence.DSL.Examples.{name}

open Hence.DSL
set_option maxRecDepth 96000
set_option maxHeartbeats 48000000

def src : List Nat := {lp.literal(source)}
def edited : List Nat := {lp.literal(source.replace(before, after))}
abbrev links := Examples.{name}.links.addresses

example : PoolSource.Translation src links Examples.{name} := ⟨by decide +kernel⟩

example : (PoolSource.parse edited links).toOption ≠ some Examples.{name} := by
  decide +kernel
""")
            if name == "Stable":
                with module.open("a") as out:
                    out.write("""
abbrev pricedPool := Examples.Stable.bind Examples.Stable.links Examples.Stable.wiring (feeDivisor := 2501)
example : PoolSource.Translation edited links pricedPool := ⟨by decide +kernel⟩
""")
            if name in ("V1", "Liquidity"):
                priced = (lp.ROOT / f"examples/pools/projects/Fee{name}.hence").read_bytes()
                with module.open("a") as out:
                    out.write(f"""
def fee : List Nat := {lp.literal(priced)}
def renamed : List Nat := {lp.literal(priced.replace(b"netPermille", b"swapFactor"))}
def literal : List Nat := {lp.literal(source.replace(b"997", b"995"))}
abbrev pricedPool := Examples.{name}.bind Examples.{name}.links Examples.{name}.wiring (netPermille := 995)
theorem priced : PoolSource.PricedTranslation fee links pricedPool 995 := ⟨by decide +kernel⟩
example : PoolSource.PricedTranslation renamed links pricedPool 995 := ⟨by decide +kernel⟩
example : PoolSource.Translation literal links pricedPool := ⟨by decide +kernel⟩
example : (PoolSource.parse literal links).toOption ≠ some Examples.{name} := by decide +kernel
example (c : Contract) : ¬PoolSource.Translation fee links c := priced.explicit
example (c : Contract) (h : PoolSource.PricedTranslation fee links c 997) : False := by
  have eq := (priced.unique h).2
  contradiction
example : (PoolSource.parse fee links).toOption ≠ some Examples.{name} := by decide +kernel
example : (PoolSource.parseWithRate fee links).toOption ≠ some (pricedPool,some 997) := by
  decide +kernel
""")
            lp.run(lp.ROOT, "env", "lean", "--trust=0", str(module))
            print(f"{name}: kernel checked the source and distinguished its mutation", flush=True)


if __name__ == "__main__":
    main()
