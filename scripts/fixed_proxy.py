"""Bind a Fixed pair upgrade to an installed proxy and exact call/exit bytes.

With --proxy-config, only the three roles admin, first and second are fixed.
The output creation bytes then exclude the constructor arguments. With
--proxy, a JSON document also specifies a deployment and a concrete history.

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
Add creation.nonce (the sender nonce before deploying first) to verify
all three consecutive CREATEs in an empty network. Each implementation
inherits the wrapper's creation gas, timestamp and argument bytes unless
overridden in first.creation or second.creation. Without creation.nonce
both implementations are assumed to contain the supplied code.

The generated theorem also covers arbitrary fresh direct zero-value calls
without fees after any successful wrapper creation with the certified images.
It checks one-word reply bounds symbolically on both DSLs, and requires the
combined request keys to pass the storage separation test.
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


def implementation(version, name):
    short = version[0]
    return f"""⟨{version}Image, {version}.slots, {version}.pairBase, {version}.condition, router{short},
        {version}.events, _root_.{name}.methods, gs{short}, reads{short}, writes{short}, true⟩"""


class _Wrapper:
    providers = ()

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

    def models(self, specs):
        # The quantified and concrete results must use the exact same
        # models and constructor plan as the package certificates.
        self.declarations = "".join(
            f"def {v}Init : EVM.Bytes := {boot}\ndef {v}Image : EVM.Bytes := {code}\n"
            for v, _, boot, code, _ in specs)
        self.declarations += f"def proxyInit : EVM.Bytes := {list(self.wrapper)}\n"
        old, new = (spec[1] for spec in specs)
        return f"""proxyInit pE _root_.{old}.init
      {implementation('Earlier', old)}
      {implementation('Later', new)} migrate"""


class Template(_Wrapper):
    gated = False
    modules = ("IR.Auto.Batch.PairProxyTemplate",)
    arguments = b""
    count = None
    launch = False

    def __init__(self, roles, trust):
        from account_proxy import Config
        if len(roles) != 3:
            raise ValueError("--proxy-config requires admin, first and second addresses")
        admin, one, two = [address(value, label) for value, label in
                           zip(roles, ("admin", "first", "second"))]
        if len({admin, one, two}) != 3:
            raise ValueError("both implementations and admin must be distinct")
        self.closed = auto_trust.Tactics(trust).closed
        self.proxy = Config.runtime_for(admin, one, two, wide=True, gated=self.gated)
        self.config = f"⟨{admin},{one},{two},true⟩"

    def claim(self, _, specs):
        models = self.models(specs)
        self.declarations += f"def proxyConfig : Proof.Account.Proxy.Config := {self.config}\n"
        old, new = (f"_root_.{spec[1]}" for spec in specs)
        self.proof = f"""theorem templateChecked : PairProxy.checkTemplate proxyConfig proxyInit
    Earlier.creationPlan {old}.methods {new}.methods = true := by
  {self.closed}
"""
        self.witness = ("PairProxy.template Earlier.certified (PairProxy.Model.verified Later.certified) "
                        "compatible (by rfl) (by rfl) (by verify_proxy_replies) "
                        "(by verify_proxy_replies) templateChecked")
        return f"PairProxy.Template proxyConfig {models}"


class Proxy(_Wrapper):
    deliver = ("PairProxy.deliver Earlier.certified (PairProxy.Model.verified Later.certified) "
               "compatible (by rfl) (by rfl) ")

    def __init__(self, path, trust):
        self.closed = auto_trust.Tactics(trust).closed
        doc = json.loads(path.read_text(), object_pairs_hook=verify.unique)
        fields(doc, "--proxy", "proxy", "first", "second", "admin", "creation", "calls")
        self.launch = isinstance(doc["creation"], dict) and "nonce" in doc["creation"]
        self.modules = ("IR.Auto.Batch.PairProxyLaunch" if self.launch else "IR.Auto.Batch.PairProxyDelivery",)
        sites, images = [], []
        for key in ("proxy", "first", "second"):
            section = doc[key]
            overrides = ("creation",) if self.launch and key != "proxy" else ()
            fields(section, key, "address", "runtime", optional=overrides)
            sites.append(address(section["address"], key))
            images.append(payload(section["runtime"], key))
        host, one, two = sites
        admin = address(doc["admin"], "admin")
        if len(set(sites)) != 3 or admin in sites:
            raise ValueError("proxy, both implementations and admin must be distinct")
        if not isinstance(doc["calls"], list) or not doc["calls"]:
            raise ValueError("--proxy needs a nonempty list of calls")

        def request(row, label, *more):
            optional = ("timestamp", "nonce") if label == "creation" else ("timestamp",)
            fields(row, label, "from", "gas", "data", *more, optional=optional)
            sender = address(row["from"], label)
            if sender in sites:
                raise ValueError(f"{label} sender must be outside the installed contracts")
            return (sender, nat(row["gas"], label), payload(row["data"], label),
                    nat(row.get("timestamp", 0), label))

        creator, gas, data, now = request(doc["creation"], "creation")
        self.prefix = ""
        if self.launch:
            nonce = nat(doc["creation"]["nonce"], "creation.nonce")
            if nonce + 3 >= 2**64:
                raise ValueError("insufficient nonce space for three CREATEs")

            def seed(key):
                values = doc[key].get("creation", {})
                fields(values, key + ".creation", optional=("timestamp", "gas", "data"))
                when = nat(values.get("timestamp", now), key)
                budget = nat(values.get("gas", gas), key)
                suffix = payload(values.get("data", doc["creation"]["data"]), key)
                return f"⟨{when},{budget},{suffix}⟩"

            self.prefix = f"""def proxyLaunch : PairProxy.Launch :=
  ⟨{nonce}, {seed("first")}, {seed("second")}⟩
"""
        calls, expected = [], []
        previous = now
        for i, row in enumerate(doc["calls"]):
            label = f"calls[{i}]"
            sender, budget, calldata, timestamp = request(row, label, "exit", "output")
            if self.launch and timestamp < previous:
                raise ValueError(f"{label} timestamp precedes deployment or the previous call")
            previous = timestamp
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

    def claim(self, _, specs):
        models = self.models(specs)
        self.declarations += self.scenario + self.prefix
        old, new = (f"_root_.{spec[1]}" for spec in specs)
        check = f"""PairProxy.test proxyScenario proxyInit EarlierImage LaterImage
    Earlier.creationPlan {old}.methods {new}.methods Earlier.pairReadIds Earlier.pairWriteIds
    Later.pairReadIds Later.pairWriteIds"""
        universal = f"PairProxy.Universal proxyScenario.config {models}"
        concrete = f"PairProxy.Delivered proxyScenario {models}"

        # Keep both clauses on exactly the same bytes, inferred groups and
        # migration function, including inside Launch.Checked's ledger binder.
        def prove(ok):
            return (f"PairProxy.Delivered.generalize ({self.deliver}{ok}) "
                    "(by verify_proxy_replies) (by verify_proxy_replies)")

        if self.launch:
            names = "proxyScenario EarlierInit LaterInit"
            check = f"(proxyLaunch.prepare {names}).any (fun peers =>\n    {check} peers)"
            claim = f"(proxyLaunch.Checked {names} fun peers =>\n    {universal} ∧\n    {concrete} peers)"
            self.witness = f"PairProxy.Launch.checked proxyChecked (fun peers good => {prove('good')})"
        else:
            claim = f"({universal} ∧\n    {concrete})"
            self.witness = prove("proxyChecked")
        self.proof = f"""theorem proxyChecked : {check} = true := by
  {self.closed}
"""
        return claim
