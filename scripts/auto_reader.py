"""Check inherited methods and scalar reader clients through both epochs of a CREATE proxy."""
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
import checked
import lake_build
from auto_upgrade import read_hex
from hence_alpha import discover  # Resolve before an Anvil sandbox prepends bench/hence.py.
import verify_auto
import view_link
import view_router


@dataclass(frozen=True)
class Reader:
    source: bytes
    creation: bytes
    runtime: bytes
    abi: list
    base: int
    total: int

    @classmethod
    def read(cls, source, package, peer, target, trust, *, check=False):
        """Reconstruct the original link for comparison. Never import a supplied proof."""
        raw = source.read_bytes()
        verify_auto.require_source(raw)
        with TemporaryDirectory(dir=verify_auto.WORK) as tmp:
            snapshot = Path(tmp) / "reader.hence"
            snapshot.write_bytes(raw)
            views = discover(snapshot)
        if (views["engine"] != "static" or not views.get("evidence") or
                any(r["mode"] != "certified" for r in views["evidence"])):
            raise ValueError("--migration-reader requires certified scalar views")
        view_link.select(views, {"abi": peer.abi, "ast": {"contract": peer.contract}})
        address = f"0x{target:040x}"
        if package.is_symlink() or not package.is_dir() or any(
                p.is_symlink() or not p.is_file() for p in package.iterdir()):
            raise ValueError("expected a regular scalar reader package")
        images = (read_hex(package / "creation.hex", 49152), read_hex(package / "runtime.hex", 24576)) if check else None
        files, expected, binding, total = view_link.compose(
            raw, address, views, peer.raw, peer.creation, peer.runtime, peer.proof.encode(), peer.abi,
            kind=peer.constructor_kind, trust=trust, images=images)
        # The proxy theorem discharges the forwarding proof from scratch. If
        # the peer used native or solver assumptions, additionally replay the
        # original direct link to check its independent historical receipt.
        if trust:
            module = view_link.VERSION if peer.parameterized else view_link.MODULE
            view_router.deliver(package, views, module, files, expected, binding, verify_only=True,
                                audit=auto_trust.Audit(trust, ("Generated",)))
        else:
            view_router.compare(package, files)
        init = bytes.fromhex(files["creation.hex"])
        rt = bytes.fromhex(files["runtime.hex"])
        base = checked.loads(files["meter.json"])["creationIntrinsic"]
        abi = checked.loads((package / "abi.json").read_text())
        if not isinstance(abi, list) or any(not isinstance(m, dict) or m.get("type") != "function" or
                                            not isinstance(m.get("name"), str) for m in abi):
            raise ValueError("malformed reader ABI")
        return cls(raw, init, rt, abi, base, total)

    def client(self, index, target):
        proof = view_router.client(self.source, f"0x{target:040x}", self.creation, self.runtime,
                                   self.base, self.total, linked=True)
        return proof.replace("Hence.StaticViews", f"Hence.MigrationReader{index}")

    def request(self, index, expected):
        ns = f"MigrationReader{index}"
        fields = (f"{list(self.source)}, {list(self.creation)}, {list(self.runtime)}" if expected else
                  f"{ns}.source, {ns}.init, {ns}.rt")
        return f"⟨{fields}, {self.base}, {self.total}⟩"


def request(readers, expected):
    return "[" + ", ".join(r.request(i, expected) for i, r in enumerate(readers)) + "]"


def by_name(peer):
    return dict(zip((m["name"] for m in peer.abi if m["type"] == "function"), peer.fees, strict=True))


def reserve(fee, retained):
    return max(retained * 64, fee + fee // 63)


LOOKUP = 46  # Worst case across the checked ProxyWidths index modes.


def forwarding(size):
    words = (size + 31) // 32
    memory = max(words, 4)  # 100-byte return window
    return 4769 + 3 * words + 3 * memory + memory**2 // 512


def proxy_budget(size, fee):
    """Enter the proxy with room to copy the canonical request and return the child result."""
    return forwarding(size) + LOOKUP + reserve(fee, 20)


def minimum_left(size, gas):
    """Auto.proxyFloor, after paying the 20-gas success path of the proxy."""
    return max(0, (gas - LOOKUP - forwarding(size)) // 64 - 20)


def joint(a, b):
    """Quote each original method in both epochs using its static wire width."""
    first, second = by_name(a), by_name(b)
    # StaticABI.size counts the parser's flattened words. A tuple in abi.json
    # is one argument but contributes two words to the proxy copy.
    for m in a.contract["methods"]:
        name, size = m["name"], 4 + 32 * len(m["inputs"])
        if name not in second:
            raise ValueError(f"missing metered replacement method: {name}")
        left, right = proxy_budget(size, first[name]), proxy_budget(size, second[name])
        budget = max(left, right)
        yield name, left, right, budget, minimum_left(size, budget)


def rights(a, b):
    return [(name, left, right) for name, left, right, _, _ in joint(a, b)]


def schedule(readers, a, b):
    """Untrusted per-method estimates. Lean recalculates the complete table."""
    def budget(count, fee):
        return 22 * count + 117 + 2602 + reserve(4841 + LOOKUP + reserve(fee, 20), 30)

    first, second = by_name(a), by_name(b)
    result = []
    for reader in readers:
        rows = []
        for entry in reader.abi:
            name = entry["name"]
            if name not in first or name not in second:
                raise ValueError(f"missing metered reader dependency: {name}")
            rows.append((name, budget(len(reader.abi), first[name]), budget(len(reader.abi), second[name])))
        result.append(rows)
    return result


def sites(placement, count):
    """Propose the next CREATE addresses. Migration.Placement checks them in order."""
    sender, nonce, _ = placement
    if not 0 < count <= 2**64 - 4 - nonce:
        raise ValueError("--migration-create needs nonce space for the supplied readers")
    proc = lake_build.run(verify_auto.ROOT, "env", "lean", "--run", "scripts/ComputeCreate.lean",
                          str(sender), str(nonce + 3), str(count), capture_output=True, text=True)
    if proc.returncode or len(proc.stdout.splitlines()) != count:
        raise ValueError(proc.stdout + proc.stderr)
    return tuple(map(int, proc.stdout.splitlines()))


def funding(readers, a, b, expected, keep_behavior=False, reader_sites=()):
    import json
    from auto_spec import quote, seq
    if not (a.fees and b.fees):
        raise ValueError("--funded requires both implementation packages built with --gas")
    fees = (verify_auto.checked_fees(json.dumps(a.abi), a.fees) + " " +
            verify_auto.checked_fees(json.dumps(b.abi), b.fees)) if expected else "Earlier.fees Later.fees"

    def quote_rows(rows):
        return seq(f"({quote(name)}, {left}, {right})" for name, left, right in rows)

    table = seq(quote_rows(rows) for rows in schedule(readers, a, b))
    subject = "StaticFunded" if a.parameterized or b.parameterized else "ProxyFunded"
    if keep_behavior:
        subject = f"ProxyClients {list(reader_sites)}" if readers else "ProxyRights"
        subject += f" {quote_rows(rights(a, b))}"
    return f"{subject} {request(readers, expected)} {fees} {table}"


def proof(readers, tactics, first, second, funded=False, keep_behavior=False):
    # Each branch compares only its own method set. A global plan equality
    # would incorrectly reject an unrelated change to a public method.
    branches = " | ".join("rfl" for _ in readers)
    obligations = "\n".join(f"  · exact ⟨MigrationReader{i}.certified,by {tactics.closed}⟩"
                            for i in range(len(readers)))
    lemma = "withFunding" if funded else "withReaders"
    deployment = "StaticDeployment" if first.parameterized or second.parameterized else "BoundedSequence"
    prices = f" Earlier.metered Later.metered (by {tactics.closed})" if funded else ""
    versions = f"({first.introduction} Earlier.verified) ({second.introduction} Later.verified){prices}"
    outer = ""
    if funded and keep_behavior:
        declared = f"(by unfold Migration.Declared; {tactics.closed})"
        if readers:
            outer = f"  refine ⟨?_,by unfold Migration.Placement Proof.Bundle.Placed; {tactics.closed}⟩\n"
        outer += f"  refine ProxyFunded.withRights ?_ {versions}\n    {declared} {declared}\n"
    coverage = f"""  intro reader member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with {branches}
{obligations}""" if readers else "  simp"
    return f"""by
{outer}  refine {deployment}.{lemma} sequence {versions} ?_
{coverage}"""


def differences(readers, a, b):
    wanted = {m["name"] for reader in readers for m in reader.abi if m["type"] == "function"}
    later = {m["name"]: m for m in b.contract["methods"]}
    for m in a.contract["methods"]:
        if m["name"] in wanted and m != later.get(m["name"]):
            yield f"reader dependency changed or missing: {m['name']}"
