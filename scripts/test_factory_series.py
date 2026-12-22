"""python3 -B scripts/test_factory_series.py

Apply the generated factory certificate to one and four successful
publications on a synthetic funded ledger. The first peer already has
code and state. CREATE targets have ETH but no code or nonce.
"""
import lake_build
from test_atomic_factory import ROOT, build, hexfile, raw
import verify_atomic_factory as factory

MODULE = "Hence.IR.Auto.FactorySeries"

CHECKS = """
namespace Hence.Request
open IR.Auto IR.Auto.ServiceReplay World World.Execution FactorySeries

def profile : Profile := ⟨net.cfg, codeFactory, boot, body, MAKE_SITE, 0x1972⟩

-- Use the Refines clause of the compiler's actual Required certificate.
theorem valid : Valid profile := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := delivered
  exact h

def payer : Address := 0x200
def peer : Address := 0x300
def startBalance : Nat := 10^18
def seeded : State :=
  {ledger := {
    state := {current := fun a s => if a == peer then s+3 else 0}
    code := fun a => if a == profile.owner then profile.code else if a == peer then [0] else []
    nonce := fun a => if a == profile.owner then 1 else if a == peer then 8 else 0
    balance := fun a => if a == payer then startBalance else 13}}

def issue (n : Nat) (limit := 1000000) : Option Issue := do
  let asset := Fin.ofNat (2^160) (peer.val+n)
  let payload := EVM.write 4 (IR.FactoryABI.selector profile.cfg.createABI) ++ EVM.write 32 asset.val
  let i ← Request.funded payer profile.owner 0 payload limit 19 0
  return ⟨asset, EVM.Create.address profile.owner (n+1), i⟩

def batch := ((List.range 4).mapM (fun n => issue n)).getD []

def inspect (k : State) : Bool :=
  batch.length == 4 && k.ledger.nonce profile.owner == 5 &&
  k.ledger.balance payer < startBalance && k.ledger.nonce payer == 1 &&
  k.ledger.code peer == [0] && k.ledger.nonce peer == 8 &&
  k.ledger.balance peer == 13 && k.ledger.state.current peer 100 == 103 &&
  batch.all fun x =>
    k.ledger.state.current profile.owner x.asset.val == x.pool.val &&
    k.ledger.state.current x.pool 0 == x.asset.val && k.ledger.balance x.pool == 13

def controls : Bool := Id.run do
  let some x := issue 0 | return false
  let some y := issue 1 | return false
  let some low := issue 1 50000 | return false
  let poor := {seeded with ledger := {seeded.ledger with balance := fun _ => 0}}
  let busy := {seeded with ledger := {seeded.ledger with code :=
    fun a => if a == y.pool then [0] else seeded.ledger.code a}}
  let stale := {seeded with ledger := {seeded.ledger with state := {current :=
    fun a s => if a == profile.owner && s == y.asset.val then 1 else 0}}}
  return (FactorySeries.run profile seeded [x]).isSome && (FactorySeries.run profile poor [x]).isNone &&
    (FactorySeries.run profile busy [x,y]).isNone && (FactorySeries.run profile stale [x,y]).isNone &&
    [[y,x], [x,{y with asset := payer}], [x,{y with pool := x.pool}], [x,{y with asset := x.asset}], [x,low],
     [x,{y with input := {y.input with keep := false}}]].all (fun xs => (FactorySeries.run profile seeded xs).isNone)

example : controls = true := by native_decide
theorem readyForReplay :
    ∃ k, FactorySeries.run profile seeded batch = some k ∧ Published profile seeded batch k ∧
      Funds.total k.ledger.balance ≤ Funds.total seeded.ledger.balance ∧
      (∀ x ∈ batch, Calls.precompile x.pool = false) ∧ inspect k = true := by
  obtain ⟨k,ran,published,ok⟩ :=
    FactorySeries.certify (j := seeded) (xs := batch) (next := inspect) valid (by native_decide)
  exact ⟨k,ran,published,published.total,published.native,ok⟩
#print axioms readyForReplay
end Hence.Request
"""


def proof():
    files = factory.market.read(ROOT / "examples/historical", factory.SOURCES)
    for name in factory.market.IMAGES:
        files[name] = (raw(hexfile(ROOT / "backend" / ("market." + name))) + "\n").encode()
    names, ids = factory.schema(files)
    boot, code = build(next(factory.market.images(files)), compact=True, **names)
    sites, _ = factory.auto_entry.factory(code, *ids)
    expected, generated = factory.request(files, boot, code, plan=(names, ids))
    return (f"import {MODULE}\n" + expected + generated.removeprefix("import Expected\n") +
            CHECKS.replace("MAKE_SITE", "⟨%d,%d⟩" % sites["create"]))


def main():
    lake_build.build(*factory.MODULES, MODULE)
    result = lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin",
                            input=proof(), text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    print("Certified four CREATE requests and rejected invalid deployment prefixes")


if __name__ == "__main__":
    main()
