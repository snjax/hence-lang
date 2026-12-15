"""Check both routes into pricing on generated Market runtimes."""
import subprocess

import market_find as registry
import market_replay as replay
import market_routes as routes
from test_market_routes import variant

MODULE = "FormalEVM.IR.Auto.ServiceRouteSource"


def certificate(source, plan, code, labels):
    claim = routes.claim(labels).replace("ServiceRoutes.Certificate", "ServiceRouteSource.Certificate")
    gas = labels["factoryGas"]
    parts = [f"import {MODULE}", replay.prelude(source, plan, code, labels),
             replay.admission(plan, labels), replay.decoding(plan, code, labels),
             routes.generate(plan, code, labels, replay.OPS, replay.entry_steps),
             registry.generate(plan, code, labels),
             f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {claim} {gas} := by
  fail_if_success exact (routed.execution.resolve (gas := {gas+1}) factoryLookup).source
  exact (routed.execution.resolve factoryLookup).source
end FormalEVM.Request
"""]
    return replay.auto_trust.instrument("\n".join(parts), "native", ("Candidate",))[0]


def main():
    replay.lake_build.build(MODULE, replay.MODULE, replay.BOOT)
    source = replay.DEFAULT.read_text()
    versions = [source, variant(source)]
    layouts = set()
    for text, plan in zip(versions, replay.market.trade_plans(versions), strict=True):
        code, labels, _ = replay.market.link_runtime(plan)
        layouts.add((labels["routeInputPricing"], labels["routeOutputPricing"]))
        try:
            report = replay.audit(replay.check(certificate(text, plan, code, labels)))
        except subprocess.CalledProcessError as error:
            raise AssertionError(error.stdout + error.stderr) from error
        names = {item["name"].split(".")[2] for item in report["additional"]}
        assert {"factoryLookup", "routed", "peerTests0_block0", "peerTests1_block0", "decoding"} <= names
        assert {f"hop{i}_{part}" for i in range(8) for part in ["gate", "jump"]} <= names
    assert len(layouts) == 2
    print("Market route source and resolution verified on original and changed DSL with direct and factory peers")


if __name__ == "__main__":
    main()
