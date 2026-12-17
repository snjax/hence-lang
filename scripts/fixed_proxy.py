"""Bind a Fixed pair upgrade to an installed proxy and exact call/exit bytes.

The JSON document contains three installed contracts named proxy, first
and second, each with address and runtime, an admin address, creation
and a nonempty calls array. The wide proxy is Config.runtime(wide=True)
from account_proxy. Each request has from, gas, data and optional timestamp
(default 0). Calls also supply exit (returned, reverted or exception) and
output. Use ordinary 20-byte addresses and 0x-prefixed hex bytes. Gas and
timestamp are natural numbers.

The constructor data is the ABI suffix for the first package. A call's gas
is its entry-frame budget. Calls open fresh transactions with zero ETH and
no fee accounting, all effects kept. The wrapper creation is verified.
Both implementation accounts are assumed to contain the supplied code.
"""
import json
import re

import auto_trust
import verify


def fields(row, label, *keys, optional=()):
    if not isinstance(row, dict) or set(keys) - row.keys() or row.keys() - set(keys) - set(optional):
        raise ValueError(f"{label} requires {', '.join(keys)}" +
                         (f" and optionally {', '.join(optional)}" if optional else ""))


def address(value, label):
    if not isinstance(value, str) or not re.fullmatch(r"0x[0-9a-fA-F]{40}", value) or int(value, 16) <= 10:
        raise ValueError(f"{label} requires an ordinary 20-byte address")
    return int(value, 16)


def payload(value, label):
    if not isinstance(value, str) or not re.fullmatch(r"0x(?:[0-9a-fA-F]{2})*", value):
        raise ValueError(f"{label} requires 0x-prefixed bytes")
    return list(bytes.fromhex(value[2:]))


def nat(value, label):
    if type(value) is not int or not 0 <= value < 2**256:
        raise ValueError(f"{label} requires a uint256 integer")
    return value


class Proxy:
    modules = ("IR.Auto.Batch.PairProxyDelivery",)
    providers = ()
    witness = ("PairProxy.deliver Earlier.certified (PairProxy.Model.verified Later.certified) "
               "compatible (by rfl) (by rfl) proxyChecked")

    def __init__(self, path, trust):
        self.closed = auto_trust.Tactics(trust).closed
        doc = json.loads(path.read_text(), object_pairs_hook=verify.unique)
        fields(doc, "--proxy", "proxy", "first", "second", "admin", "creation", "calls")
        sites, images = [], []
        for key in ("proxy", "first", "second"):
            section = doc[key]
            fields(section, key, "address", "runtime")
            sites.append(address(section["address"], key))
            images.append(payload(section["runtime"], key))
        host, one, two = sites
        admin = address(doc["admin"], "admin")
        if len(set(sites)) != 3 or admin in sites:
            raise ValueError("proxy, both implementations and admin must be distinct")
        if not isinstance(doc["calls"], list) or not doc["calls"]:
            raise ValueError("--proxy needs a nonempty list of calls")

        def request(row, label, *more):
            fields(row, label, "from", "gas", "data", *more, optional=("timestamp",))
            sender = address(row["from"], label)
            if sender in sites:
                raise ValueError(f"{label} sender must be outside the installed contracts")
            return (sender, nat(row["gas"], label), payload(row["data"], label),
                    nat(row.get("timestamp", 0), label))

        creator, gas, data, now = request(doc["creation"], "creation")
        calls, expected = [], []
        for i, row in enumerate(doc["calls"]):
            label = f"calls[{i}]"
            sender, budget, calldata, timestamp = request(row, label, "exit", "output")
            output = payload(row["output"], label)
            status = row["exit"]
            if status == "exception" and not output:
                expected.append(".exception")
            elif status in ("returned", "reverted"):
                expected.append(f".{status} {output}")
            else:
                raise ValueError(f"{label} needs returned, reverted or exception with empty output")
            calls.append(f"{{frame := ⟨{host},{host},{sender},0,{calldata},{budget},false⟩, "
                         f"opening := some {{timestamp := {timestamp}}}}}")
        self.count = len(calls)
        self.arguments = bytes(data)
        self.proxy = bytes(images[0])
        self.scenario = f"""def proxyScenario : PairProxy.Scenario where
  config := ⟨{admin},{one},{two},true⟩
  proxy := {images[0]}
  first := {images[1]}
  second := {images[2]}
  request := ⟨{now},{creator},{host},0,{gas},[]⟩
  data := {data}
  calls := [{', '.join(calls)}]
  expected := [{', '.join(expected)}]
"""

    def prepare(self, earlier):
        """Use the constructor inference over the same pinned local source.
        Only the byte proposal is used. Lean rechecks it against the plan
        of the earlier package, including guards and exact suffix policy.
        """
        import fixed_views as views
        source, ns, files = earlier
        driver = "\n".join(line for line in views.fixed.CONSTRUCTOR.read_text().splitlines()
                           if not line.startswith("import "))
        request = views._prelude(ns, source) + "\n" + driver + f"""
#eval FormalEVM.IR.Auto.Batch.Timed.printPlan _root_.{ns}.init
  FormalEVM.FixedRequest.scalarSlots (some FormalEVM.FixedRequest.accountBase)
"""
        raw = views.fixed._lake("env", "lean", "--stdin", source=request)
        plan = json.loads(raw.splitlines()[-1])
        del plan["width"]
        plan["allow_suffix"] = views._suffix_hint(bytes.fromhex(files["creation.hex"]))
        self.wrapper = views.constructor.creation(self.proxy, **plan)

    def claim(self, _, specs):
        # Keep the installation supplied by the user separate from the two
        # independently regenerated images. Their equality is a Lean goal.
        self.declarations = "".join(
            f"def {v}Init : EVM.Bytes := {boot}\ndef {v}Image : EVM.Bytes := {code}\n"
            for v, _, boot, code, _ in specs)
        self.declarations += f"def proxyInit : EVM.Bytes := {list(self.wrapper)}\n" + self.scenario
        old, new = (f"_root_.{spec[1]}" for spec in specs)
        self.proof = f"""theorem proxyChecked : PairProxy.test proxyScenario proxyInit EarlierImage LaterImage
    Earlier.creationPlan {old}.methods {new}.methods Earlier.pairReadIds Earlier.pairWriteIds
    Later.pairReadIds Later.pairWriteIds = true := by
  {self.closed}
"""
        return f"""PairProxy.Delivered proxyScenario proxyInit pE {old}.init
      ⟨EarlierImage, Earlier.slots, Earlier.pairBase, Earlier.condition, routerE,
        Earlier.events, {old}.methods, gsE, readsE, writesE, true⟩
      ⟨LaterImage, Later.slots, Later.pairBase, Later.condition, routerL,
        Later.events, {new}.methods, gsL, readsL, writesL, true⟩ migrate"""
