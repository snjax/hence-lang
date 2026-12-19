"""Encode concrete Cancun receipts for re-execution on the certified images."""
import csv
from hashlib import sha256
import io
import re

from fixed_project_history import Workload, transaction_access


def _hex(value, width=None):
    if (not isinstance(value, str) or not re.fullmatch(r"0x(?:[0-9a-fA-F]{2})*", value)
            or (width is not None and len(value) != 2 + 2*width)):
        raise ValueError("expected hex data of the declared width in receipt")
    return value


def _bytes(value):
    data = _hex(value)
    if data == "0x":
        return "[]"
    return f"(EVM.write {(len(data)-2)//2} {data})"


EXHAUSTED = ("out of gas", "out of gas: not enough gas for reentrancy sentry")


def _exit(row, *, allow_exhaustion=False):
    if allow_exhaustion and row.get("error") in EXHAUSTED:
        if row.get("output") != "0x" or row.get("ok", False) is not False:
            raise ValueError("out of gas requires an empty failed result")
        return ".exception"
    if (not {"error", "output"} <= row.keys() or row["error"] not in (None, "execution reverted")
            or row.get("ok", row["error"] is None) is not (row["error"] is None)):
        raise ValueError("expected a return or a revert in receipt")
    return (".returned " if row["error"] is None else ".reverted ") + _bytes(row["output"])


def _log(row):
    if (not isinstance(row, dict) or row.keys() != {"address", "topics", "data"} or
            not isinstance(row["topics"], list) or len(row["topics"]) > 4):
        raise ValueError("expected an EVM log")
    topics = ", ".join(_hex(t, 32) for t in row["topics"])
    return f'⟨{_hex(row["address"], 20)}, [{topics}], {_bytes(row["data"])}⟩'


def _call(row):
    # Destinations, senders, frame nesting and call types checked by Workload.
    if row["value"] not in (0, "0x0"):
        raise ValueError("only zero-value project replay is supported")
    return f'{row["from"]}, {row["to"]}, {_bytes(row["input"])}'


def _child(row, *, allow_exhaustion=False):
    transaction_access(row, child=True)
    kind = ".staticCall" if row["type"] == "STATICCALL" else ".call 0"
    return f"⟨{kind}, {_call(row)}, {_exit(row, allow_exhaustion=allow_exhaustion)}⟩"


def _transaction(t, roles, used):
    limit = t.get("gasLimit")
    now = t.get("timestamp", 0)
    if type(now) is not int or not 0 <= now < 2**256:
        raise ValueError("expected uint256 timestamp in receipt")
    if type(limit) is not int or not 0 < used <= limit < 2**64 or not isinstance(t.get("logs"), list):
        raise ValueError("expected receipt logs and gas within gasLimit")
    # Only the client's stepTree checks exhaustion of both parent and children.
    client = t["type"] == "CALL" and roles.get(t.get("role")) == 0
    exhausted = t.get("error") in EXHAUSTED
    if exhausted and (not client or t.get("ok") is not False or t["logs"] or used != limit):
        raise ValueError("expected a client call with full gas consumption and no logs")
    if t["type"] == "CREATE":
        if t.get("output") != "runtime" or t.get("error", True) is not None:
            raise ValueError("creation must return its runtime")
        idx = roles[t["role"]]
        deploy, result = f"some {idx}", f".returned image{idx}"
    else:
        deploy, result = "none", _exit(t, allow_exhaustion=exhausted)
    logs = ", ".join(map(_log, t["logs"]))
    children = ", ".join(_child(c, allow_exhaustion=client) for c in t["children"])
    access = transaction_access(t)
    return f"⟨{deploy}, {_call(t)}, {limit}, {used}, {now}, {result}, [{logs}], [{children}], {access}, []⟩"


def gas_column(data, name, count):
    records = csv.reader(io.StringIO(data.decode()), delimiter="\t")
    header = next(records, [])
    if (not isinstance(name, str) or name == "index" or name not in header
            or "index" not in header or len(set(header)) != len(header)):
        raise ValueError("expected a distinct gas column in TSV")
    pos, index = header.index(name), header.index("index")
    values = []
    for i, row in enumerate(records, 1):
        if len(row) != len(header) or row[index] != str(i) or not re.fullmatch(r"[0-9]+", row[pos]):
            raise ValueError(f"expected indexed gas record {i}")
        values.append(int(row[pos]))
    if len(values) != count:
        raise ValueError("gas and history lengths differ")
    return values


NETWORK = "Batch.ProjectReplay.ProjectNetwork"
SYMBOLIC = "Batch.ProjectReplay.ProjectSymbolic"


def role_evidence(pos, i, direct):
    member = "(.tail _ " * pos + "(.head _)" + ")" * pos
    policy = (f"(fun _ => by rfl) (fun _ => clearImage{i})" if direct else
              "(by intro h; contradiction) (by intro h; contradiction)")
    return member, policy


def _role_lists(roles, modes):
    others = "[" + ", ".join(f"(init{i}, image{i})" for i in modes) + "]"
    peers = "[" + ", ".join(f"({i}, {address})" for i, address in roles) + "]"
    return others, peers


def _composition(roles, inputs, modes, certificate, tag, starts):
    """One proof tree for arbitrary deployments and concrete call histories."""
    others, peers = _role_lists(roles, modes)
    images = f"((init0, image0) :: {others})"
    model = f"({NETWORK}.main {inputs[0]})"
    rule = f"({NETWORK}.clientRule {certificate})"
    for pos, (i, address) in enumerate(roles):
        member, policy = role_evidence(pos, i, modes[i])
        active = starts(pos, member)
        args = f"{images} {tag} {i} {address} {inputs[i]}{modes[i]}"
        model = f"({NETWORK}.combine {model}\n      ({NETWORK}.provider {args}))"
        instance = (f"({NETWORK}.providerRule (i := {i}) (x := {address}) Provider{i}.certified "
                    f"{policy} leaf{i} (by rfl) {member} {active})")
        rule = f"({NETWORK}.Applies.both {rule}\n      {instance})"
    return others, images, peers, model, rule


def _deployments(indices):
    deployments = [f"peer{j}" for j in range(len(indices))]
    binders = " ".join(["rootDeploy", *deployments])
    records = "[" + ", ".join(deployments) + "]"
    roles = [(i, d + ".addr") for i, d in zip(indices, deployments, strict=True)]
    return binders, records, roles


def static_admission(indices, modes, certificate, client):
    """Admit arbitrary future direct calls without running a journal prefix."""
    binders, records, roles = _deployments(indices)
    others, peers = _role_lists(roles, modes)
    leaves = ", ".join(f"leaf{i}" for i in modes)
    claim = (f"(∀ {binders} : {SYMBOLIC}.Deploy,\n      {SYMBOLIC}.StaticAdmission init0 image0 {others} "
             f"{client}.init targets {records} rootDeploy {peers} {client}.methods rd0 wr0)")
    proof = (f"(fun {binders} => {SYMBOLIC}.staticAdmission {certificate} fixed routed supplied "
             f"(by simp only [images, List.all_cons, List.all_nil, {leaves}, Bool.and_self]) rfl supportedImages)")
    return claim, proof


def family(indices, inputs, modes, certificate, closed, client):
    """No concrete trace, no trusted addresses or imported initial storage."""
    binders, records, roles = _deployments(indices)
    tag = f"({SYMBOLIC}.history deploymentImages {records} rootDeploy)"
    others, images, peers, model, rule = _composition(
        roles, inputs, modes, certificate, tag,
        lambda _, mem: f"({SYMBOLIC}.active valid selectedRoles {mem})")
    definition = f"def deploymentImages : Batch.ProjectReplay.Images := {images}"
    check = ("theorem supportedImages : deploymentImages.all (fun i => "
             f"World.Execution.Coverage.accepts i.2) = true := by {closed}")
    claim = (f"(∀ {binders} : {SYMBOLIC}.Deploy,\n      {SYMBOLIC}.Family init0 image0 {others} "
             f"{client}.init targets {records} rootDeploy {peers} {model})")
    proof = (f"(fun {binders} => {SYMBOLIC}.family {certificate}.installed supportedImages "
             f"(fun valid selectedRoles => {rule}))")
    return definition, check, claim, proof


def _results(tag, images, roles, inputs, modes):
    result = f"({NETWORK}.clientResult {inputs[0]})"
    for i, address in roles:
        args = f"{images} {tag} {i} {address} {inputs[i]}{modes[i]}"
        result = f"({NETWORK}.combine {result}\n      ({NETWORK}.providerResult {args}))"
    return result


def _domains(roles, names, prefix=None):
    """Actual frames, plus address-specific setup calls before the first client CREATE."""
    provider, keys = (("providerDomain", "providerKeys") if prefix is None else
                      (f"startedDomain {prefix}", "startedKeys"))
    client = f"_root_.{names[0]}"
    domains = f"({SYMBOLIC}.clientDomain {client}.methods rd0 wr0)"
    resolve = f"{SYMBOLIC}.clientKeys"
    for i, address in roles:
        row = f"({SYMBOLIC}.{provider} {address} _root_.{names[i]}.methods rd{i} wr{i})"
        domains = f"({SYMBOLIC}.merge {domains}\n      {row})"
        resolve = f"({SYMBOLIC}.both {resolve} {SYMBOLIC}.{keys})"
    return domains, resolve


def automatic(indices, inputs, modes, names, prior, admission):
    """Instantiate the receipt projections on arbitrary future calls, once per address."""
    binders, records, roles = _deployments(indices)
    tag = f"({SYMBOLIC}.history deploymentImages {records} rootDeploy)"
    others, peers = _role_lists(roles, modes)
    client = f"_root_.{names[0]}"
    domains, resolve = _domains(roles, names)
    result = _results(tag, "deploymentImages", roles, inputs, modes)
    claim = (f"(∀ {binders} : {SYMBOLIC}.Deploy,\n      {SYMBOLIC}.Automatic init0 image0 {others} "
             f"{client}.init targets {records} rootDeploy {peers} {client}.methods rd0 wr0 "
             f"{domains} {result})")
    # Share the proofs of Family and StaticAdmission. All witnesses live inside
    # Delivery's existential and are unified by the expected type.
    proof = (f"({SYMBOLIC}.derive (fun prior admit {binders} => "
             f"{SYMBOLIC}.automatic (admit {binders}) (prior {binders}) {resolve})\n"
             f"      {prior[1]}\n      {admission[1]})")
    return f"({prior[0]} ∧\n    {admission[0]} ∧\n    {claim})", proof


def model(client, slots, *, typed_errors):
    """Bind the error catalogue to the same scoped DSL as the endpoints."""
    errors = f", errors := declared_errors {client.removeprefix('_root_.')}" if typed_errors else ""
    return f"{{ctor := {client}.init, methods := {client}.methods, slots := {slots}{errors}}}"


class Replay:
    # render() prepends a materialization check in input-only modes.
    materialized = False

    def __init__(self, workload, file, column):
        self.workload = workload
        data = file.read_bytes()
        self.used = gas_column(data, column, workload.rows)
        self.column, self.digest = column, sha256(data).hexdigest()
        self.steps = [_transaction(t, workload.roles, gas)
                      for t, gas in zip(workload.trace, self.used, strict=True)]

    def report(self):
        return dict(**self.workload.summary(), gasSha256=self.digest, column=self.column,
                    gasUsed=sum(self.used))

    def roles(self, fields, indices):
        return [(i, self.workload.addresses[f]) for f, i in zip(fields, indices, strict=True)]

    def network(self, index, fields, indices, inputs, modes, certificate, closed, names):
        """Use the checked activation as a common starting point for all future requests."""
        tag = f"trace{index}"
        ns = NETWORK
        roles = self.roles(fields, indices)
        others, images, peers, model, rule = _composition(
            roles, inputs, modes, certificate, tag, lambda pos, _: f"{tag}Start{pos}")
        proof = [f"theorem {tag}Ready : {ns}.available {images} {peers} {tag} = true := by {closed}"]
        result = _results(tag, images, roles, inputs, modes)
        keys = f"({ns}.clientKeys _root_.{names[0]}.methods Client.pairReadIds Client.pairWriteIds)"
        resolve = f"{ns}.resolveClient"
        for pos, (i, address) in enumerate(roles):
            start = f"{tag}Start{pos}"
            proof.append(f"theorem {start} : Batch.ProjectReplay.Bootstrap.starts {i} {address} "
                         f"{tag} = true := by {closed}")
            keys = (f"({ns}.join {keys}\n      ({ns}.providerKeys {tag} {address} "
                    f"_root_.{names[i]}.methods Provider{i}.pairReadIds Provider{i}.pairWriteIds))")
            resolve = f"({ns}.Resolves.both {resolve} {ns}.resolveProvider)"
        params = f"init0 image0 {others} {peers} {tag}"
        proof.append(f"theorem {tag}Executed : {ns}.replay {params} {keys} = true := by {closed}")
        claim = f"({ns}.Certified {params} {model} ∧\n      {ns}.Replayed {params} {result})"
        return claim, "\n".join(proof), f"{ns}.complete {tag}Ready {rule} {tag}Executed {resolve}"

    def continuations(self, index, fields, indices, inputs, modes, certificate, closed, names):
        """Preserve the original checked network and add the arbitrary suffix."""
        claim, proofs, term = self.network(index, fields, indices, inputs, modes, certificate, closed, names)
        tag = f"trace{index}"
        roles = self.roles(fields, indices)
        others, peers = _role_lists(roles, modes)
        domains, resolve = _domains(roles, names, tag)
        result = _results(tag, f"((init0, image0) :: {others})", roles, inputs, modes)
        future = (f"{SYMBOLIC}.AutomaticAfter init0 image0 {others} {peers} {tag} "
                  f"_root_.{names[0]}.methods rd0 wr0 {domains} {result}")
        bound = tag + ("Checked.2.1" if self.materialized else "Checked.1")
        leaves = ", ".join(f"leaf{i}" for i in modes)
        after = (f"{SYMBOLIC}.automaticAfter {certificate} fixed routed supplied "
                 f"(by simp only [images, List.all_cons, List.all_nil, {leaves}, Bool.and_self]) "
                 f"rfl {bound} {resolve}")
        return (f"({claim} ∧\n    {future})", proofs,
                f"{SYMBOLIC}.extend ({term}) ({after})")

    def definition(self, tag, images):
        steps = ",\n  ".join(self.steps)
        return f"def {tag} : List ProjectReplay.Transaction := [\n  {steps}]", ""

    def render(self, index, fields, indices, client, closed, *, targets="targets",
               slots="Client.slots", tables=False, typed_errors=False, replay="Batch.ProjectReplay.firstDivergence"):
        tag = f"trace{index}"
        peers = ", ".join(f"({i}, {address})"
                          for i, address in self.roles(fields, indices))
        images = ", ".join(f"(init{i}, image{i})" for i in range(1 + max(indices, default=0)))
        definition, valid = self.definition(tag, images)
        def statement(ids):
            client_model = model(client, slots, typed_errors=typed_errors)
            if tables:
                client_model = (f"(Batch.ProjectReplay.withTables {client_model} Client.accountBase "
                                f"Client.pairBase {ids} {tag})")
            return (valid + f"Batch.ProjectReplay.binds {client}.init {targets} [{peers}] {tag} = true ∧\n    "
                    f"{replay} [{images}] {client_model} {tag} = none")

        # Required quantifies the table ids of the same PairCertificate. Only
        # the proof module has the compiled witnesses that instantiate them.
        concrete = statement("Client.pairReadIds Client.pairWriteIds")
        proof = f"theorem {tag}Checked : {concrete} := by\n  {closed}"
        return definition, f"({statement('rd0 wr0')})", proof, tag + "Checked"


class CreationReplay(Replay):
    """Bind a prefix to constructor inputs. Lean computes each receipt."""
    materialized = True

    def __init__(self, rows, client, fields, indices, digest, *, allow_prices=False):
        from collections import Counter
        self.balances = {}
        self.prices = []
        optional = {"accessList", "gasPrice"} if allow_prices else {"accessList"}
        roles = {**dict(zip(fields, indices, strict=True)), client: 0}
        if not isinstance(rows, list) or len(rows) != len(roles):
            raise ValueError("expected one deployment per role, client last")
        addresses, trace, self.steps = {}, [], []
        for i, row in enumerate(rows, 1):
            if not isinstance(row, dict) or row.keys() - optional != {
                    "role", "from", "to", "input", "gasLimit", "timestamp"}:
                raise ValueError("deployment expects role, from, to, input, gasLimit, timestamp and optional accessList")
            if "gasPrice" in row and (type(row["gasPrice"]) is not int or not 0 <= row["gasPrice"] < 2**256):
                raise ValueError("expected uint256 gasPrice on deployment")
            self.prices.append(row.get("gasPrice"))
            role, gas, now = row["role"], row["gasLimit"], row["timestamp"]
            if (not isinstance(role, str) or role not in roles or role in addresses or
                    (role == client) != (i == len(rows))):
                raise ValueError("expected one deployment per role, client last")
            if type(gas) is not int or not 0 <= gas < 2**64 or type(now) is not int or not 0 <= now < 2**256:
                raise ValueError("expected uint64 gasLimit and uint256 timestamp")
            sender, addr = _hex(row["from"], 20).lower(), _hex(row["to"], 20).lower()
            if addr in addresses.values():
                raise ValueError("deployment addresses must be distinct")
            addresses[role] = addr
            self.steps.append(f"⟨{roles[role]}, {sender}, {addr}, {_bytes(row['input'])}, "
                              f"{gas}, {now}, {transaction_access(row)}⟩")
            trace.append(dict(row, index=i, type="CREATE", children=[]))
        self.workload = Workload(digest, addresses, [], Counter(), 0, len(rows), trace, roles)

    @property
    def priced(self):
        return any(price is not None for price in self.prices)

    def definition(self, tag, images):
        steps = ",\n  ".join(self.steps)
        result = f"{tag}Result.getD []"
        prefix = extra = ""
        balances = ", ".join(f"({a}, {v})" for a, v in self.balances.items())
        if self.priced:
            prices = ", ".join("none" if p is None else f"some {p}" for p in self.prices)
            prefix = (f"def {tag}Opening : ProjectReplay.Funds := [{balances}]\n"
                      f"def {tag}Prices : List (Option Nat) := [{prices}]\n"
                      f"def {tag}Paid := ProjectReplay.settleCreates {tag}Opening {tag}Prices ({result})\n")
            extra = f"{tag}Paid.toOption.isSome = true ∧\n    "
            result = f"ProjectReplay.withFunds ({tag}Paid.toOption.getD []) ({result})"
        elif self.balances:
            result = f"ProjectReplay.withFunds [{balances}] ({result})"
        return (f"def {tag}Creates : List ProjectReplay.CreateInput := [\n  {steps}]\n"
                f"def {tag}Result := ProjectReplay.materialize [{images}] {tag}Creates\n"
                f"{prefix}def {tag} : List ProjectReplay.Transaction := {result}",
                f"{tag}Result.isSome = true ∧\n    {extra}")

    def report(self):
        return dict(source="constructor inputs", sha256=self.workload.digest,
                    deployments=self.workload.rows, addresses=self.workload.addresses,
                    check="ProjectReplay.materialize", receipts="computed", addressesSupplied=True)


class InputReplay(Replay):
    """Compute a complete Fixed-project trace in Lean, including provider setup calls."""
    materialized = True

    def __init__(self, path, client, fields, indices):
        import json
        from verify import unique
        if not isinstance(client, str) or not client or client in fields:
            raise ValueError("history.clientRole must be distinct from provider roles")
        data = path.read_bytes()
        rows = json.loads(data, object_pairs_hook=unique)
        if not isinstance(rows, list) or not all(isinstance(r, dict) for r in rows):
            raise ValueError("expected a list of project inputs")
        deploy = CreationReplay([r for r in rows if "role" in r], client, fields, indices,
                                sha256(data).hexdigest())
        self.workload = deploy.workload
        self.execution = self.domains = None
        deployments = iter(deploy.steps)
        self.steps = []
        live = set()
        for row in rows:
            sender = _hex(row.get("from"), 20).lower()
            if sender in self.workload.addresses.values():
                raise ValueError("project transaction sender must be external")
            if "role" in row:
                self.steps.append(".create " + next(deployments))
                live.add(self.workload.addresses[row["role"]])
                continue
            if row.keys() - {"accessList"} != {"from", "to", "input", "gasLimit", "timestamp"}:
                raise ValueError("call expects from, to, input, gasLimit, timestamp and optional accessList")
            address = _hex(row["to"], 20).lower()
            if address not in live:
                raise ValueError("call destination has no preceding deployment")
            gas, now = row["gasLimit"], row["timestamp"]
            if type(gas) is not int or not 0 <= gas < 2**64 or type(now) is not int or not 0 <= now < 2**256:
                raise ValueError("expected uint64 gasLimit and uint256 timestamp")
            self.steps.append(f".call {sender} {address} {_bytes(row['input'])} {gas} {now} {transaction_access(row)}")

    @property
    def replays(self):
        return (self,)

    def definition(self, tag, images):
        steps = ",\n  ".join(self.steps)
        return (f"def {tag}Inputs : List ProjectReplay.Action := [\n  {steps}]\n"
                f"def {tag}Result := ProjectReplay.execute [{images}] {tag}Inputs\n"
                f"def {tag} : List ProjectReplay.Transaction := {tag}Result.getD []",
                f"{tag}Result.isSome = true ∧\n    ")

    def collect(self, text):
        import json

        def output(marker, length):
            rows = [json.loads(line.removeprefix(marker)) for line in text.splitlines()
                    if line.startswith(marker)]
            if len(rows) != 1 or not isinstance(rows[0], list) or len(rows[0]) != length:
                raise ValueError(f"missing or incomplete project execution report {marker}")
            return rows[0]

        result = output("HENCE_PROJECT ", len(self.steps))
        scopes = output("HENCE_DOMAINS ", 1 + max(self.workload.roles.values()))
        domains = {}
        for i, entries in enumerate(scopes):
            name = f"provider{i}" if i else "client"
            roles = {self.workload.addresses[k]: k for k, j in self.workload.roles.items() if i == j}
            keys, by_role = set(), {}
            for entry in entries:
                role = roles.pop(f"0x{entry['target']:040x}", None)
                if role is None:
                    raise ValueError("unexpected address in project scope report")
                pairs = [(f"0x{x:040x}", f"0x{y:040x}") for x, y in entry["allowances"]]
                keys.update(pairs)
                by_role[role] = dict(requests=entry["requests"], allowances=sorted(pairs))
            if roles:
                raise ValueError("missing address in project scope report")
            domains[name] = dict(requests=sum(r["requests"] for r in by_role.values()),
                                 allowances=sorted(keys), roles=by_role)
        if (sum(d["requests"] for d in domains.values()) !=
                len(result) - self.workload.rows + sum(t["children"] for t in result)):
            raise ValueError("incomplete call coverage in project scope report")
        if self.execution is not None and (self.execution != result or self.domains != domains):
            raise ValueError("conflicting project execution reports")
        self.execution, self.domains = result, domains

    def describe_scopes(self, info, *, scalar, requests, peer_requests):
        for tag, manual in (("client", requests), ("peer", peer_requests)):
            if tag == "client" and scalar:
                info[tag + "ScopeSource"] = "scalar"
            elif manual is not None:
                info[tag + "ScopeSource"] = "explicit"
            else:
                info[tag + "ScopeSource"] = "execution"
                info[tag + "ScopeRequests"] = sum(d["requests"] for image, d in self.domains.items()
                                                  if (image == "client") == (tag == "client"))

    def report(self):
        info = dict(source="project inputs", sha256=self.workload.digest,
                    deployments=self.workload.rows, addresses=self.workload.addresses,
                    transactions=len(self.steps), addressesSupplied=True,
                    check="ProjectReplay.execute", receipts="computed")
        if self.execution is not None:
            info.update(execution=self.execution, scopes=self.domains, gasUsed=sum(r["gasUsed"] for r in self.execution),
                        nested=sum(r["children"] for r in self.execution))
        return info
