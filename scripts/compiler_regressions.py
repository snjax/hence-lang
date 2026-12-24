"""Compiler regression checks. Linked checks use Anvil only with FIXED_ANVIL=1."""
import argparse
import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend.constructor import creation, lean_plan
from scripts import lake_build


def constructor_probe(infer):
    # Same input copied twice, an untouched slot, a caller, a literal, two
    # nonzero guards and a block-relative deadline. No protocol-specific code.
    runtime = bytes.fromhex("602a5f5260205ff3") + bytes(8)
    types = ["uint", "address", "address"]
    writes = [(2, "arg", 0), (3, "arg", 0), (1, "arg", 1), (0, "sender", 0), (6, "lit", 42)]
    options = dict(nonzero=[0, 2], deadline=(5, 86400))

    def emit(**changes):
        plan = dict(runtime=runtime, types=types, bindings=writes, **options)
        return creation(**(plan | changes))

    init = emit()
    controls = [
        emit(types=["uint", "uint", "address"]),
        emit(nonzero=[0, 1]),
        emit(deadline=(5, 86401)),
        emit(bindings=[(4, "arg", 0)] + writes[1:]),
        emit(bindings=[(2, "arg", 1)] + writes[1:]),
        init.replace(bytes.fromhex("9111600b57"), bytes.fromhex("9110600b57"), 1),
        emit(runtime=runtime[:-1] + b"\x01"),
    ]
    if any(len(b) != len(init) for b in controls[1:]) or len(set([init, *controls])) != 1 + len(controls):
        raise AssertionError("constructor controls did not create distinct mutations")
    ns = "Hence.ConstructorProbe"
    source = lean_plan(ns, types, writes, **options)
    # Omit default pair guards even in generated certificates for old archives.
    assert emit(distinct=[]) == init
    assert lean_plan(ns, types, writes, distinct=[], **options) == source
    assert "distinct" not in source
    pairs = [[0, 2], [2, 1]]
    guarded = emit(distinct=pairs)
    assert "distinct := [(0, 2), (2, 1)]" in lean_plan(ns, types, writes, distinct=pairs, **options)
    # Entry + loader, two address checks, two nonzero checks, then both pairs.
    offset = 24 + 2*10 + 2*8
    assert guarded[offset:offset+24] == bytes.fromhex(
        "61001051 61005051 14600b57 61005051 61003051 14600b57")
    assert guarded[offset+24:] == init[offset:]
    for i, j in [(0, 3), (-1, 0), (True, 1), (1, False)]:
        try:
            emit(distinct=[(i, j)])
        except ValueError:
            continue
        raise AssertionError(f"invalid constructor indices {i}, {j}")
    # Keep the fixed-DSL inference pass out of the small release. It depends
    # on FrameLink and its full symbolic execution machinery.
    if infer:
        source = "import Hence.IR.Auto.Batch.Infer\nimport Hence.IR.Auto.Batch.Replay\n" + source
    source += f"""
namespace {ns}
open IR.Auto.Batch
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def runtime : EVM.Bytes := {list(runtime)}
def init : EVM.Bytes := {list(init)}

-- Check the supplied plan independently of the Python renderer.
example : creationPlan =
    {{ types := [.uint, .address, .address], nonzero := [0,2], delay := 86400, slot := 5,
      writes := [⟨2,.arg 0⟩, ⟨3,.arg 0⟩, ⟨1,.arg 1⟩, ⟨0,.caller⟩, ⟨6,.lit 42⟩], timed := true }} := rfl
"""
    if infer:
        source += """
open DSL.Fixed

def exampleCtor : Constructor (List Nat) :=
  boot [.scalar .uint, .scalar .address, .scalar .address] fun c x a b => show Flow (List Nat) from do
    require (x ≠ 0 ∧ b ≠ 0)
    let untilTime ← DSL.Checked.add c.time (24 * 3600)
    return [c.sender, a, x, x, 0, untilTime, 42]

def encode (xs : List Nat) := xs
def inv (_ : List Nat) := True
theorem certified : Timed.Verified init runtime creationPlan exampleCtor encode inv := by
  verify_constructor with []

-- Executable inference is a separate proposal, never a proof premise.
#guard (Timed.propose exampleCtor id).map (Timed.checked init runtime) == some true
"""
    return source + f"""
theorem accepted : Timed.checked init runtime creationPlan = true := by decide +kernel

example (data : EVM.Bytes) (r : World.Execution.Creation.Request) :
    World.Execution.Creation.run (init ++ data) r =
      Timed.receipt init runtime creationPlan data r :=
  Timed.run accepted data r

example : ({[list(b) for b in controls]} : List EVM.Bytes).all
    (fun c => !Timed.checked c runtime creationPlan) = true := by decide +kernel
end {ns}
"""


def run(*cmd):
    subprocess.run(cmd, cwd=ROOT, check=True)


def initial_balance_controls():
    lake_build.build("Hence.DSL.Fixed.Balances")
    lake_build.run(ROOT, "env", "lean", "--trust=0", "tests/FixedSingleBalance.lean", check=True)
    lake_build.run(ROOT, "env", "lean", "--trust=0", "scripts/TestStaticEffect.lean", check=True)
    run(sys.executable, "-B", "scripts/test_fixed_constructor_credit.py")
    run(sys.executable, "-B", "scripts/test_fixed_points.py")
    with TemporaryDirectory(dir=ROOT / ".work") as tmp:
        package = Path(tmp) / "Token"
        run(sys.executable, "-B", "scripts/hence_alpha.py", "build", "examples/fixed/Token.lean",
            package, "--engine", "fixed", "--trust", "native",
            "--expected-calls", "100", "--zero-transfer-percent", "20")
        run(sys.executable, "-B", "scripts/test_fixed_credit_replay.py", package)
        run(sys.executable, "-B", "scripts/test_fixed_zero_replay.py", package)
        if os.environ.get("FIXED_ANVIL") == "1":
            run(sys.executable, "-B", "scripts/test_fixed_token.py", "--package", package, "--skip-zero")


def controls(linked):
    import check

    modules = ["DSL.Fixed.Measure", "DSL.Fixed.Property", "DSL.Fixed.Contract", "Automation.Solver"]
    modules.extend(["DSL.Fixed.Arithmetic", "IR.Auto.InferArithmetic"])
    # A plain compiler release also ships replay and client replacement.
    # Build their entry modules even when the example has no recorded history.
    modules.extend(["IR.Auto.Batch.ModelReplay", "IR.Auto.Batch.CompareReplay",
                    "IR.Auto.Batch.PairObserved", "IR.Auto.Batch.PairUpgradeBooks"])
    modules.extend(["IR.Auto.Batch.ServiceTrace", "IR.Auto.Batch.MixedTokens", "IR.Auto.ServiceEquiv",
                    "IR.Auto.Batch.FixedBooks", "IR.Auto.Batch.QueryNetwork", "IR.Auto.Batch.JournalReplay",
                    "IR.Auto.Batch.JournalPartition", "IR.Auto.Batch.JournalDirect",
                    "IR.Auto.Batch.ProjectInputs", "IR.Auto.Batch.JournalReport", "IR.Auto.Batch.JournalDialogue"])
    modules.extend(["DSL.Examples.Quota", "DSL.Examples.QuotaReport", "DSL.Exchange.Actions", "DSL.Syntax"])
    modules.append("IR.Auto.InferProduct")
    probes = ["CheckedDistance", "SourceFits", "ServiceEffects", "ServiceTrace", "ServiceEvery", "ServiceEquiv", "FixedMeasure", "FixedProperties",
              "Activation", "ModelReplay", "ValueReplay", "CompareReplay"]
    modules.extend(["IR.Auto.WorldProperty", "IR.Auto.FrameGas", "DSL.Source.Factory", "IR.Auto.Batch.GetterGas"])
    modules.extend(["IR.Auto.CreationGas", "IR.Auto.ConstructorGas"])
    modules.extend(["IR.Auto.FlowBound", "IR.Auto.OffsetFlow"])
    probes.extend(["AutoWorld", "AutoWorldProperty", "MemoryBranch", "EmitInv"])
    modules.append("DSL.ThreePool.Liquidity")
    probes.append("ProductRate")
    if linked:
        modules.extend(["Market.StaticTail", "ThreePool.StaticTail", "IR.Auto.ServiceTail"])
        modules.extend(["IR.Auto.Batch.PairReasonGas", "IR.Auto.Remote.Sequence.PairGuard",
                        "Market.Code", "Exchange.State", "DSL.Exchange.Program", "CurveLP.Text", "CurveLP.Catalog", "CurveLP.Replay", "ThreePool.Storage",
                        "IR.Auto.Batch.JournalCheck", "IR.Auto.Batch.JournalBook", "ThreePool.ShareReads", "ThreePool.LocalFrames", "ThreePool.MoveFrames", "IR.Auto.Batch.JournalHandoff", "CurveLP.Wire", "DSL.Exchange.Fee"])
        modules.extend(["IR.Auto.Batch.JournalClosed", "ThreePool.AddressArguments"])
        probes.extend(["TextAudit", "ParticipantInputs", "JournalBudget", "MoveFrames"])
        probes.extend(["JournalABI", "JournalSelfProbe", "Protected", "SwapFee", "LedgerClosure", "LedgerMiss", "LedgerWire"])
        probes.extend(["JournalBook", "JournalFunding", "LocalFrames", "JournalWriter", "JournalPartition", "JournalShortGas", "JournalDirect", "JournalProbe", "LeafBudget", "TreeBudget", "ServiceBudget"])
        modules.extend(["IR.Auto.Batch.TokenEstimates", "IR.Auto.Batch.RoleSeed",
                        "IR.Auto.ServiceNetwork", "IR.Auto.ServiceRoots", "Market.NetworkDelivery", "Market.Network"])
        modules.extend(["IR.Auto.Batch.ServiceLeaves", "Market.Book"])
        probes.extend(["ServiceNetwork", "ServiceRoots", "ServiceLeaves", "ServiceSlotPolicy", "ServiceVisits",
                       "ServiceRootAudits", "ServiceProjection", "ServiceFunds", "ServiceRootInputs", "FundedInputs", "TokenPeers", "JournalTree"])
        modules.extend(["IR.Auto.Batch.PairScope", "IR.Auto.Batch.PairProduct", "IR.Auto.Batch.PairLiquidity",
                        "IR.Auto.Batch.Reentry", "IR.Auto.Batch.ProjectReceipts", "IR.Auto.Batch.ProjectExecution",
                        "IR.Auto.Batch.ProjectTemplate", "IR.Auto.Batch.ProjectAfter",
                        "IR.Auto.Batch.ProjectProviders", "IR.Auto.Batch.ProjectProxy"])
        modules.extend(["IR.Auto.Batch.PairTriple", "IR.Auto.Batch.PairScopedProvider",
                        "IR.Auto.Batch.PairSupply", "DSL.Fixed.Balances"])
        modules.extend(["IR.Auto.Batch.PairStock", "IR.Auto.Batch.PairMixedResults"])
        probes.extend(["RoleShares", "RoleSeed", "RoleInventory", "PairDomain", "PairInterleave",
                       "PairMixedResults", "PairNetwork", "FixedReentry", "ServiceUnlocked", "ProjectNetwork", "ProjectSymbolic",
                       "ProjectUpgrade", "ProjectContinuation", "ProjectProviders", "ProjectExecution", "ProjectDirect"])
        modules.extend(["IR.Auto.SelectDialogue", "DSL.Fixed.Peer", "DSL.Fixed.Post", "DSL.Fixed.PostExpr", "IR.Auto.Batch.Post",
                        "DSL.Fixed.CheckedMax", "IR.Auto.Batch.Property", "IR.Auto.Batch.Assumed", "IR.Auto.InferRemote",
                        "IR.Auto.InferSends", "IR.Auto.Interfaces", "IR.Auto.Remote.Scanned", "IR.Auto.Batch.TokenPeer",
                        "IR.Auto.Batch.TokenCoverage", "IR.Auto.Batch.RoleValues", "IR.Auto.Batch.RoleHistory", "IR.Auto.Batch.RoleDialogue", "IR.Auto.Batch.RoleProduct", "IR.Auto.Batch.RoleLiquidity", "IR.Auto.Batch.AccountPeer", "IR.Auto.Batch.RoleAccounts", "CurveLP.External", "ThreePool.Linked", "IR.Auto.InferRoles", "IR.Auto.Batch.TokenBudget", "IR.Auto.Batch.Funded", "IR.Auto.Batch.LeafRead", "ThreePool.ReadGas", "ThreePool.MoveGas", "ThreePool.LiquidityGas", "ThreePool.LocalGas", "ThreePool.QueryGas", "ThreePool.GetterGas"])
        probes.extend(["FixedDialogue", "FixedChecked", "FixedMax", "FixedMin", "FixedState", "TimedProperty", "Assumed", "InferRemote", "InferSends", "FixedPeer", "TokenPeer",
                       "TokenSends", "RoleTokens", "RoleHistory", "RoleBalances", "RoleAssets", "ExtractGetter", "RoleAccounts", "Ordered", "TokenCoverage", "TokenValues", "TokenBudget", "TokenMoveBudget", "RemoteLocal", "MoveLocal", "FramePlan"])
        modules.extend(["ThreePool.Code", "CurveLP.Code", "CurveLP.Replay", "CurveLP.Bootstrap", "CurveLP.Catalog", "LP.Catalog"])
        modules.extend(["IR.Auto.ProxyJournal", "IR.Auto.Batch.PairProxyTemplate", "IR.Auto.Batch.PairProxyLaunch"])
        modules.extend(["IR.Auto.Batch.GuardedNetwork", "IR.Auto.Batch.GuardedUpgrade",
                        "IR.Auto.Batch.GuardedFunding"])
        probes.extend(["PairGate", "PairRelay", "PairRelayStep", "PairProxyReturns", "GuardedUpgrade",
                       "ProxyAdmin", "PairGatedSeries", "GuardedUniversal", "GuardedFunding"])
        probes.extend(["LeafReplay", "StaticQueries", "StaticExhaustion", "StaticChildGas", "JournalPaymentGas",
                       "LedgerCatalog", "Allowance", "ProxyJournal", "PairProxy"])
        modules.extend(["IR.Auto.Batch.JournalReplay", "IR.Auto.Batch.PairProxyReturns", "IR.Auto.Remote.Sequence.Linear"])
        modules.extend(["DSL.Fixed.AssumeBounds", "DSL.Fixed.Describe", "DSL.Fixed.Requests", "DSL.Fixed.Ordered",
                        "IR.Auto.Batch.Invariant", "DSL.Exchange.Full", "IR.Auto.Remote.Sequence.ErrorReplay",
                        "IR.Auto.Batch.SequenceGas"])
        probes.extend(["FixedErrors", "ScannedTotal"])
        probes.extend(check.LINKED_PROBES)
    lake_build.build(*("Hence." + mod for mod in modules))
    lake_build.run(ROOT, "env", "lean", "--trust=0", "--run", "tests/SourceStorage.lean", check=True)
    if linked:
        lake_build.run(ROOT, "env", "lean", "--trust=0", "tests/PairScopedProvider.lean", check=True)
    check.lean_suite(("--trust=0", f"scripts/Test{probe}.lean") for probe in probes)


def typed_error_suite():
    import check

    # This entry point also runs directly, outside check.py's frozen build.
    # Resolve all imports once before starting independent read-only workers.
    lake_build.build("Hence")
    check.fixed_suite(check.FIXED_TYPED_TESTS)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true",
                        help="also replay linked certificates, constructor and balance checks")
    parser.add_argument("--upgrade-projects", nargs=2, type=Path, metavar=("OLD", "NEW"),
                        help="also replay a SharePool upgrade against two existing project bundles")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    # Audit source coverage before starting the expensive proof jobs.
    import check
    check.check_imports([ROOT / "Hence.lean", *sorted((ROOT / "Hence").rglob("*.lean"))])
    run(sys.executable, "-B", "scripts/test_audit_output.py")
    run(sys.executable, "-B", "scripts/test_explain_probe.py")
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        probe = Path(tmp) / "ConstructorProbe.lean"
        probe.write_text(constructor_probe(args.linked))
        modules = ["Infer", "Replay"] if args.linked else ["Timed"]
        lake_build.build(*("Hence.IR.Auto.Batch." + mod for mod in modules))
        lake_build.run(ROOT, "env", "lean", "--trust=0", probe, check=True)
    print("timed constructor and seven byte mutations checked", flush=True)
    lake_build.build("Hence.IR.Auto.EventReplay", "Hence.IR.Auto.Batch.JournalCoverage",
                     "Hence.World.TailBlocks", "Hence.World.TailNonempty")
    lake_build.run(ROOT, "env", "lean", "--trust=0", "tests/TailGraph.lean", check=True)
    lake_build.run(ROOT, "env", "lean", "--trust=0", "tests/JournalCoverage.lean", check=True)
    lake_build.run(ROOT, "env", "lean", "--trust=0", "tests/GuardLimits.lean", check=True)
    lake_build.build("Hence.DSL.ThreePool.Contract", "Hence.DSL.Fixed.Json")
    lake_build.run(ROOT, "env", "lean", "--trust=0", "tests/IndexedAction.lean", check=True)
    lake_build.run(ROOT, "env", "lean", "--trust=0", "tests/ThreePoolActions.lean", check=True)
    lake_build.build("Hence.ThreePool.MoveQuote", "Hence.ThreePool.ReadBudgets",
                     "Hence.ThreePool.MoveBudgets", "Hence.ThreePool.ReadSuccess", "Hence.ThreePool.Settlement",
                     "Hence.ThreePool.Launch",
                     "Hence.IR.Auto.Batch.ProjectInputs", "Hence.Token.Image",
                     "Hence.CurveLP.Code", "Hence.CurveLP.Replay")
    for source in ("tests/StrictReads.lean", "tests/CoinTotal.lean", "tests/ReadSupply.lean",
                   "tests/MoveTotal.lean", "tests/MoveShares.lean", "tests/MoveCoinTotal.lean",
                   "tests/StrictCalls.lean", "tests/FixedOptionWord.lean",
                   "tests/ResultBounds.lean", "tests/MoveAdmission.lean", "tests/JournalSettlement.lean"):
        lake_build.run(ROOT, "env", "lean", "--trust=0", source, check=True)
    with TemporaryDirectory(dir=work) as tmp:
        # Share the paid deployment fixture without modifying the Lake cache.
        fixture = Path(tmp) / "tests/ThreePoolForecast.olean"
        fixture.parent.mkdir()
        lake_build.run(ROOT, "env", "lean", "--trust=0", "-o", fixture,
                       "tests/ThreePoolForecast.lean", check=True)
        env = lake_build.lean_environment(ROOT)
        env["LEAN_PATH"] = tmp + os.pathsep + env["LEAN_PATH"]
        for test in ("ThreePoolReadOOG", "ThreePoolMoveOOG", "ThreePoolLaunch"):
            lake_build.read(["lean", "--trust=0", f"tests/{test}.lean"], cwd=ROOT,
                            env=env, check=True)
    lake_build.run(ROOT, "env", "lean", "--trust=0", "tests/ThreePoolVectors.lean", check=True)
    lake_build.build("Hence.IR.Auto.InferReads", "Hence.IR.Auto.ActionTable",
                     "Hence.DSL.Fixed.Syntax", "Hence.DSL.Fixed.Read")
    lake_build.run(ROOT, "env", "lean", "--trust=0", "scripts/TestInferReadRows.lean", check=True)
    controls(args.linked)
    run(sys.executable, "-B", "scripts/test_market_impact.py", *(["--stages"] if args.linked else []))
    run(sys.executable, "-B", "scripts/test_market_floor.py")
    run(sys.executable, "-B", "scripts/test_market_input_limit.py")
    run(sys.executable, "-B", "scripts/test_market_sale_limit.py")
    run(sys.executable, "-B", "scripts/test_market_segments.py", *(["--linked"] if args.linked else []))
    run(sys.executable, "-B", "scripts/test_market_requests.py", *(["--linked"] if args.linked else []))
    run(sys.executable, "-B", "scripts/test_cover_flags.py")
    run(sys.executable, "-B", "scripts/test_factory_requests.py", *(["--linked"] if args.linked else []))
    run(sys.executable, "-B", "scripts/test_protocol_cover.py", *(["--linked"] if args.linked else []))
    run(sys.executable, "-B", "scripts/test_pool_public.py", *(["--linked"] if args.linked else []))
    run(sys.executable, "-B", "scripts/test_checked_relation.py")
    upgrade = (["--packages", *(p.resolve() for p in args.upgrade_projects)] if args.upgrade_projects else [])
    run(sys.executable, "-B", "scripts/test_project_upgrade.py", *upgrade,
        *(["--unscoped"] if args.linked else []), *(["--gated-proxy"] if args.linked and upgrade else []))
    run(sys.executable, "-B", "scripts/test_proxy_relay.py")
    run(sys.executable, "-B", "scripts/test_proxy_widths.py")
    run(sys.executable, "-B", "scripts/test_proxy_runtime.py")
    run(sys.executable, "-B", "scripts/test_auto_sum_property.py")
    run(sys.executable, "-B", "scripts/test_indexed_relation.py")
    if args.linked:
        run(sys.executable, "-B", "scripts/test_bounded_upgrade.py")
        run(sys.executable, "-B", "scripts/test_indexed_migration.py", "--packages",
            *(["--anvil"] if os.environ.get("FIXED_ANVIL") == "1" else []))
    run(sys.executable, "-B", "scripts/test_relation_runtime.py")
    run(sys.executable, "-B", "scripts/test_relation_mixed.py",
        *(["--anvil"] if os.environ.get("FIXED_ANVIL") == "1" else []))
    run(sys.executable, "-B", "scripts/test_property_replay.py", *(["--linked"] if args.linked else []))
    run(sys.executable, "-B", "scripts/test_auto_sum_system.py",
        *(["--linked"] if args.linked else []))
    run(sys.executable, "-B", "scripts/test_guarded_providers.py", *(["--lean"] if args.linked else []))
    run(sys.executable, "-B", "scripts/test_pair_preflight.py")
    run(sys.executable, "-B", "scripts/test_fixed_forecast_audit.py")
    run(sys.executable, "-B", "scripts/test_book_history.py",
        *(["--linked"] if args.linked and os.environ.get("FIXED_ANVIL") == "1" else []))
    if not args.linked:
        run(sys.executable, "-B", "scripts/test_fixed_predictions.py", "--parser-only")
    run(sys.executable, "-B", "scripts/proxy_admin.py", "--check")
    for script in ("test_lake_build.py", "test_fixed_batch.py", "test_fixed_property.py", "test_fixed_arithmetic.py", "test_auto_storage.py",
                   "test_property_factory.py", "test_ratio_property.py", "test_auto_share_ledger.py", "test_auto_loan_book.py", "test_auto_columns.py",
                   "test_auto_tuple.py", "test_auto_radix.py", "test_auto_limbs.py", "test_auto_rounding.py",
                   "test_affine_chain.py", "test_auto_probe.py"):
        run(sys.executable, "-B", f"scripts/{script}", *(["--linked"] if args.linked else []))
    for name in ("dispatch", "sized", "packed"):
        subprocess.run([sys.executable, "-B", f"scripts/test_fixed_{name}.py"], cwd=ROOT,
                       env={**os.environ, "FIXED_LEAN": "1" if args.linked else "0"}, check=True)
    run(sys.executable, "-B", "scripts/test_fixed_rules.py", *(["--lean", "--roles"] if args.linked else []))
    for name in ("test_pool_workspace", "test_pool_cli", "test_stable", "test_stable_cache", "test_beta_pools",
                 "test_pool_closure", "test_delivery_closure", "test_native_replay",
                 "test_auto_unique", "test_auto_ambiguity", "test_auto_cover", "test_auto_conformance",
                 "test_auto_relation_gas",
                 "test_pool_scenario", "test_auto_explain", "test_fixed_move_layout", "test_fixed_skip_unlimited",
                 "test_fixed_sender", "test_fixed_weights", "test_fixed_views", "test_fixed_remote_price",
                 "test_auto_binary", "test_auto_uniform", "test_fixed_project", "test_fixed_pair_variants",
                 "test_fixed_share_payments", "test_fixed_project_inputs", "test_value_replay"):
        run(sys.executable, "-B", f"scripts/{name}.py")
    if not args.linked:
        run(sys.executable, "-B", "scripts/test_pool_project.py", "Projects.test_region_bytes")
    if args.linked:
        lake_build.build("Hence.Market.InputBook", "Hence.Market.StateHistory", "Hence.DSL.Fixed.Bounds")
        for test in ("tests/FixedNestedBounds.lean", "tests/MarketSegments.lean", "tests/MarketExecuted.lean",
                     "scripts/TestServiceNetwork.lean"):
            lake_build.run(ROOT, "env", "lean", "--trust=0", test, check=True)
        run(sys.executable, "-B", "scripts/test_service_network.py")
        run(sys.executable, "-B", "scripts/test_market_route_orders.py")
        run(sys.executable, "-B", "scripts/test_market_factory_history.py")
        run(sys.executable, "-B", "scripts/test_market_next_probe.py")
        run(sys.executable, "-B", "scripts/test_dynamic_abi.py")
        run(sys.executable, "-B", "scripts/test_storage_suffix.py")
        run(sys.executable, "-B", "scripts/test_text_binding.py")
        run(sys.executable, "-B", "backend/curve_lp.py", "--check")
        run(sys.executable, "-B", "scripts/test_storage_paths.py")
        run(sys.executable, "-B", "scripts/test_auto_debit.py")
        run(sys.executable, "-B", "scripts/test_auto_unique.py", "--linked")
        run(sys.executable, "-B", "scripts/test_fixed_wide_profile.py")
        run(sys.executable, "-B", "scripts/test_fixed_remote_image.py")
        run(sys.executable, "-B", "scripts/test_fixed_remote.py")
        run(sys.executable, "-B", "scripts/test_fixed_remote_math.py")
        run(sys.executable, "-B", "scripts/test_fixed_read_series.py")
        run(sys.executable, "-B", "scripts/test_fixed_mixed_read.py")
        run(sys.executable, "-B", "scripts/test_fixed_mixed_calls.py")
        run(sys.executable, "-B", "scripts/test_fixed_rounding.py")
        run(sys.executable, "-B", "scripts/test_fixed_sends.py")
        run(sys.executable, "-B", "scripts/test_lift_errors.py")
        run(sys.executable, "-B", "scripts/test_fixed_continuations.py")
        run(sys.executable, "-B", "scripts/test_fixed_sender_link.py")
        run(sys.executable, "-B", "scripts/test_fixed_constructor_cli.py", "--linked")
        initial_balance_controls()
        run(sys.executable, "-B", "scripts/test_fixed_local_moves.py")
        run(sys.executable, "-B", "scripts/test_fixed_dialogue.py")
        run(sys.executable, "-B", "scripts/test_fixed_product_roles.py")
        for topic in ("product", "liquidity", "flows"):
            subprocess.run([sys.executable, "-B", f"scripts/test_fixed_infer_{topic}.py"],
                           env={**os.environ, "FIXED_LEAN": "1"}, check=True)
        run(sys.executable, "-B", "scripts/test_fixed_infer_coverage.py")
        run(sys.executable, "-B", "scripts/test_fixed_pair_flows.py")
        run(sys.executable, "-B", "scripts/test_pair_replay.py")
        run(sys.executable, "-B", "scripts/test_fixed_pair_invariant.py")
        run(sys.executable, "-B", "scripts/test_fixed_delegated_guards.py")
        if os.environ.get("FIXED_ANVIL") == "1":
            run(sys.executable, "-B", "scripts/test_fixed_delegated_gas.py")
        run(sys.executable, "-B", "scripts/test_fixed_link_scope.py")
        run(sys.executable, "-B", "scripts/test_fixed_project.py", "--linked", "--checks",
            *(["--anvil"] if os.environ.get("FIXED_ANVIL") == "1" else []))
        run(sys.executable, "-B", "scripts/test_fixed_project.py", "--receipts")
        run(sys.executable, "-B", "scripts/test_fixed_project.py", "--bad-receipts")
        run(sys.executable, "-B", "scripts/test_fixed_pair_supply.py")
        run(sys.executable, "-B", "scripts/test_pair_reserve.py")
        run(sys.executable, "-B", "scripts/test_fixed_local_entry.py")
        run(sys.executable, "-B", "scripts/test_fixed_direct_entry.py")
        subprocess.run([sys.executable, "-B", "scripts/test_fixed_mixed_jumps.py"],
                       env={**os.environ, "FIXED_LEAN": "1"}, check=True)
        run(sys.executable, "-B", "scripts/test_verify_pair_bundle.py")
        run(sys.executable, "-B", "scripts/test_fixed_certify.py", "--roles",
            "examples/fixed/QuotedMarket.lean")
        run(sys.executable, "-B", "scripts/test_fixed_measured_product.py")
        run(sys.executable, "-B", "scripts/test_fixed_liquidity_rules.py")
        run(sys.executable, "-B", "scripts/test_fixed_send_writes.py")
        run(sys.executable, "-B", "scripts/test_fixed_peer.py")
        run(sys.executable, "-B", "scripts/test_fixed_deposits.py")
        anvil = ["--anvil"] if os.environ.get("FIXED_ANVIL") == "1" else []
        run(sys.executable, "-B", "scripts/test_uint_imports.py")
        run(sys.executable, "-B", "scripts/test_partial_arithmetic.py", *anvil)
        run(sys.executable, "-B", "scripts/test_fixed_forecast_plans.py")
        run(sys.executable, "-B", "scripts/test_forecast_transcripts.py")
        run(sys.executable, "-B", "scripts/test_fixed_predictions.py", *anvil)
        run(sys.executable, "-B", "scripts/test_fixed_predictions.py", "--sequential", *anvil)
        run(sys.executable, "-B", "scripts/test_forecast_share_pool.py", *anvil)
        run(sys.executable, "-B", "scripts/test_fixed_vault_admin.py", *anvil)
        run(sys.executable, "-B", "scripts/test_fixed_send_logs.py")
        run(sys.executable, "-B", "scripts/test_fixed_send_logs.py", "--funded", *anvil)
        run(sys.executable, "-B", "scripts/test_fixed_staged.py", *anvil)
        run(sys.executable, "-B", "scripts/test_fixed_product.py")
        run(sys.executable, "-B", "scripts/test_fixed_mul_div.py")
        run(sys.executable, "-B", "scripts/test_fixed_token_link.py")
        run(sys.executable, "-B", "scripts/test_gas_inputs.py")
        run(sys.executable, "-B", "scripts/test_three_pool_gas.py")
        run(sys.executable, "-B", "scripts/test_pool_scenario.py", "--linked")
        run(sys.executable, "-B", "scripts/test_pool_project.py")
        run(sys.executable, "-B", "scripts/test_book_property.py", "--linked")
        run(sys.executable, "-B", "scripts/test_source_book.py")
        if os.environ.get("FIXED_ANVIL") == "1":
            run(sys.executable, "-B", "scripts/test_fixed_multi_events.py")
            typed_error_suite()
            run(sys.executable, "-B", "scripts/test_fixed_conserve.py")
            run(sys.executable, "-B", "scripts/test_fixed_issuance.py")
            run(sys.executable, "-B", "scripts/test_fixed_scalar_conserve.py")
            run(sys.executable, "-B", "bench/test_project_access.py")
            run(sys.executable, "-B", "scripts/test_fixed_token_reads.py")
            run(sys.executable, "-B", "scripts/test_fixed_address_gas.py")
            run(sys.executable, "-B", "scripts/test_fixed_allowances.py", "--anvil", "--trust", "native")
        run(sys.executable, "-B", "scripts/test_account_package.py")
        for test in ("test_fixed_account_transfers", "test_fixed_account_logs", "test_fixed_account_pairs", "test_fixed_accounts_link"):
            run(sys.executable, "-B", f"scripts/{test}.py", "--prebuilt",
                *(["--anvil"] if os.environ.get("FIXED_ANVIL") == "1" else []))
        run(sys.executable, "-B", "scripts/test_fixed_error_rules.py")
        run(sys.executable, "-B", "scripts/test_fixed_error_upgrade.py")
        run(sys.executable, "-B", "scripts/test_fixed_upgrade.py")
        run(sys.executable, "-B", "scripts/test_fixed_address_upgrade.py")
        run(sys.executable, "-B", "scripts/test_fixed_pair_upgrade.py")
        run(sys.executable, "-B", "scripts/test_fixed_pair_reserve.py")
        run(sys.executable, "-B", "scripts/test_fixed_table_migration.py")
        for proof in ("tests/FixedExtension.lean", "tests/FixedAddressExtension.lean",
                      "scripts/TestPairExtension.lean", "scripts/TestNoPeers.lean"):
            lake_build.run(ROOT, "env", "lean", "--trust=0", proof, check=True)
        run(sys.executable, "-B", "scripts/test_fixed_keep_abi.py", "--linked")
        run(sys.executable, "-B", "scripts/test_fixed_behavior.py", "--linked")
        run(sys.executable, "-B", "scripts/test_fixed_link.py", "--trust", "native")
        run(sys.executable, "-B", "scripts/test_fixed_replies.py")
        run(sys.executable, "-B", "scripts/test_fixed_roles.py")
        for action in ("receipts", "measured_swap", "measured_market", "account_roles"):
            run(sys.executable, "-B", f"scripts/test_fixed_{action}.py",
                *(["--anvil"] if os.environ.get("FIXED_ANVIL") == "1" else []))
        run(sys.executable, "-B", "scripts/test_fixed_assumed.py")
        run(sys.executable, "-B", "scripts/test_fixed_assumed_args.py", "--linked")
        run(sys.executable, "-B", "scripts/test_auto_parameter.py")
        run(sys.executable, "-B", "scripts/test_auto_batch.py")


if __name__ == "__main__":
    main()
