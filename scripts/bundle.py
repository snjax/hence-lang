"""Generate and replay a CREATE plan and literal PUSH20/GAS/CALL-family links."""
import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import lake_build
from verify import ALLOWED, ROOT, environment, unique


MODES = {"CALL": "call", "STATICCALL": "static", "DELEGATECALL": "delegate"}


def fields(obj, required, optional=()):
    if type(obj) is not dict or not set(required) <= obj.keys() <= set(required) | set(optional):
        raise ValueError(f"Expected fields {required}, optional {optional}")


def nat(value, width):
    if type(value) is not int or not 0 <= value < 1 << width:
        raise ValueError(f"Expected uint{width}")
    return value


def addr(value):
    if not isinstance(value, str) or not re.fullmatch(r"0x[0-9a-fA-F]{1,40}", value):
        raise ValueError("Expected hexadecimal address")
    result = int(value, 16)
    if result <= 10:
        raise ValueError("CREATE plan requires ordinary addresses")
    return result


def address(value):
    return f"0x{value:040x}"


def read_code(folder, file, limit):
    if not isinstance(file, str) or Path(file).is_absolute():
        raise ValueError("Expected a relative path under the plan directory")
    path = (folder / file).resolve(strict=True)
    if not path.is_relative_to(folder) or not path.is_file():
        raise ValueError("Expected an artifact in the plan directory")
    raw = path.read_text("ascii").strip().removeprefix("0x")
    if len(raw) > limit * 2 or not re.fullmatch(r"(?:[a-fA-F0-9]{2})+", raw):
        raise ValueError("Expected nonempty byte-aligned EVM hex within the size limit")
    return bytes.fromhex(raw)


def derive(sender, nonce, size):
    proc = lake_build.run(ROOT, "env", "lean", "--run", "scripts/ComputeBundle.lean",
                          str(sender), str(nonce), str(size), text=True, capture_output=True)
    if proc.returncode or len(proc.stdout.splitlines()) != size:
        raise ValueError(proc.stdout + proc.stderr)
    return [nat(int(v), 160) for v in proc.stdout.splitlines()]


def boot(image):
    """Standard nonpayable constructor, with PUSH2 above 255 bytes."""
    n = len(image)
    width = 1 if n < 256 else 2
    return (bytes([0x34, 0x60, 12 + width, 0x57, 0x5f + width]) + n.to_bytes(width) +
            bytes([0x80, 0x60, 16 + width]) + bytes.fromhex("5f395ff35b5f5ffd") + image)


def price(image):
    init = boot(image)
    size = (len(image) + 31) // 32
    intrinsic = 53000 + 2 * ((len(init) + 31) // 32) + sum(4 if x == 0 else 16 for x in init)
    return intrinsic + 31 + size * 6 + size * size // 512 + 200 * len(image)


def plan(path):
    spec = json.loads(path.read_bytes(), object_pairs_hook=unique)
    fields(spec, ("sender", "nonce", "items"), ("closed",))
    closed = spec.get("closed", True)
    if type(closed) is not bool:
        raise ValueError("Expected a boolean for closed")
    folder = path.resolve().parent
    sender = addr(spec["sender"])
    nonce = nat(spec["nonce"], 64)
    items = spec["items"]
    if type(items) is not list or not items or nonce + len(items) >= 2**64:
        raise ValueError("Expected a nonempty item list with enough nonces")
    indices = {}
    for i, item in enumerate(items):
        fields(item, ("name", "runtime"), ("address", "creation", "limit", "paid", "stores", "links"))
        name = item["name"]
        if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name) or name in indices:
            raise ValueError("Expected distinct item names")
        indices[name] = i
    targets = derive(sender, nonce, len(items))
    rows, sites = [], []
    for i, item in enumerate(items):
        if "address" in item and addr(item["address"]) != targets[i]:
            raise ValueError(f"CREATE address mismatch for item {i}")
        raw = bytearray(read_code(folder, item["runtime"], 24576))
        stores, links = item.get("stores", []), item.get("links", [])
        if type(stores) is not list or type(links) is not list:
            raise ValueError("Expected stores and links to be lists")
        for pair in stores:
            if type(pair) is not list or len(pair) != 2:
                raise ValueError("Expected a [slot,value] pair")
            for n in pair:
                nat(n, 256)
        pcs = set()
        for link in links:
            fields(link, ("pc", "target", "kind"), ("fill",))
            pc = nat(link["pc"], 16)
            target, kind, fill = link["target"], link["kind"], link.get("fill", False)
            if (not isinstance(target, str) or target not in indices or
                    not isinstance(kind, str) or kind not in MODES or
                    type(fill) is not bool or pc in pcs or pc + 23 > len(raw)):
                raise ValueError(f"Invalid link at item {i}, PC {pc}")
            pcs.add(pc)
            dest = indices[target]
            if fill:
                if ("creation" in item or raw[pc] != 0x73 or
                        raw[pc + 1:pc + 21] != bytes(20)):
                    raise ValueError("fill requires an unbound PUSH20 and an automatic constructor")
                raw[pc + 1:pc + 21] = targets[dest].to_bytes(20)
            sites.append(dict(source=i, target=dest, pc=pc, kind=kind))
        image = bytes(raw)
        init = read_code(folder, item["creation"], 49152) if "creation" in item else boot(image)
        if "paid" not in item and init != boot(image):
            raise ValueError("Custom constructor requires paid gas")
        paid = nat(item.get("paid", price(image)), 64)
        limit = nat(item.get("limit", paid), 64)
        rows.append(dict(name=item["name"], nonce=nonce+i, address=address(targets[i]),
                         limit=limit, paid=paid, stores=stores, creation=init.hex(), runtime=image.hex()))
    return dict(sender=address(sender), nonce=nonce, closed=closed, items=rows, links=sites,
                total=sum(row["paid"] for row in rows))


def direct(rows):
    """Pick a proof template only. Both templates recheck the whole plan in the kernel."""
    pairs = ", ".join(f"({row['address']}, {list(bytes.fromhex(row['runtime']))})" for row in rows)
    probe = ("import Hence.World.CodeDirect\nset_option maxRecDepth 32000\n"
             f"#eval Hence.World.Execution.Coverage.Direct.closed [{pairs}]\n")
    proc = lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin", input=probe,
                          text=True, capture_output=True)
    if proc.returncode or proc.stdout.strip() not in {"true", "false"}:
        raise ValueError("Cannot select a runtime coverage proof\n" + proc.stdout + proc.stderr)
    return proc.stdout.strip() == "true"


def source(config, *, stack=False):
    lines = [
        "import Hence.Proof.Bundle", "", "namespace Hence.GeneratedBundle",
        "open Proof.Bundle World World.Execution", "",
        "set_option maxRecDepth 32000", "set_option maxHeartbeats 8000000", "",
        f"def sender : Address := ⟨{config['sender']}, by decide⟩",
    ]
    for i, row in enumerate(config["items"]):
        post = "({} : EVM.Storage.State)"
        for k, v in row["stores"]:
            post = f"({post}.store {{}} {k} {v})"
        lines.extend([
            "", f"def part{i} : Item := {{",
            f"  target := ⟨{row['address']}, by decide⟩",
            f"  init := {list(bytes.fromhex(row['creation']))}",
            f"  image := {list(bytes.fromhex(row['runtime']))}",
            f"  limit := {row['limit']}, paid := {row['paid']}",
            f"  post := {post} }}",
        ])
    members = ",".join(f"part{i}" for i in range(len(config["items"])))
    lines.extend(["", f"def plan := [{members}]", "",
                  f"theorem certified : Certified sender {config['nonce']} plan := by certify_bundle",
                  f"theorem gas : cost plan = {config['total']} := by rfl"])
    roots = ["certified", "gas"]
    if config["closed"]:
        if stack:
            lines.insert(0, "import Hence.IR.Auto.CallTargets")
            claim, proof = "IR.Auto.CallTargets.closed (images plan)", "IR.Auto.CallTargets.execute certified"
        else:
            claim, proof = "Proof.Bundle.Closed plan", "certified.execute"
        lines.extend([
            "", f"theorem closed : {claim} = true := by decide +kernel",
            f"theorem executes : Executes sender plan := {proof} closed",
        ])
        roots.extend(["closed", "executes"])
    for n, site in enumerate(config["links"]):
        src, dst = f"part{site['source']}", f"part{site['target']}"
        pc, mode = site["pc"], MODES[site["kind"]]
        lines.extend([
            "", f"theorem site{n} : Binds plan {src} {dst} {pc} .{mode} := by bind_bundle",
            f"theorem invoke{n} {{p : Process}} {{rule : Proof.Bundle.Rule}}",
            f"    (cert : Implements {dst} rule) (live : Installed plan p.journal)",
            f"    (owner : p.env.codeAt = {src}.target) (pc : p.cpu.pc = {pc}) (j : State) :",
            f"    eval j p = dispatch rule j p {dst}.target :=",
            f"  site{n}.execute certified.valid cert live owner pc j",
        ])
        roots.extend([f"site{n}", f"invoke{n}"])
    lines.extend(["", *(f"#print axioms {root}" for root in roots), "",
                  "end Hence.GeneratedBundle", ""])
    return "\n".join(lines), roots


def replay(code, roots):
    """Only run freshly generated Lean. Never import code from the supplied directory."""
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        module = "BundleRequest"
        path = folder / (module + ".lean")
        path.write_text(code)
        env = environment(folder)
        proc = lake_build.read(["lean", "--trust=0", f"--root={folder}", "-o",
                                path.with_suffix(".olean"), path], env=env, cwd=ROOT,
                               text=True, capture_output=True)
        if proc.returncode:
            scope = (" (closed runtimes require supported instructions and resolved call targets)"
                     if "closed" in roots else "")
            raise ValueError(f"Lean rejected deployment plan{scope}\n" + proc.stdout + proc.stderr)
        results = re.findall(r"^'Hence\.GeneratedBundle\.(\w+)' "
                             r"(?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                             proc.stdout, re.M)
        if ([name for name, _ in results] != roots or
                any(set(values.split(", ")) - ALLOWED for _, values in results if values)):
            raise ValueError("Missing theorem or unexpected axioms\n" + proc.stdout)
        check = lake_build.read(["leanchecker", "-v", module], env=env, cwd=ROOT,
                                capture_output=True, text=True)
        if check.returncode or re.findall(r"^replaying (\S+)$", check.stdout, re.M) != [module]:
            raise ValueError("Kernel replay failed\n" + check.stdout + check.stderr)


def generate(path, output, check=False):
    config = plan(path)
    code, roots = source(config, stack=config["closed"] and not direct(config["items"]))
    artifacts = {"BundleRequest.lean": code, "plan.json": json.dumps(config, indent=2, sort_keys=True) + "\n"}
    for row in config["items"]:
        for stem in ("creation", "runtime"):
            artifacts[f"{row['name']}.{stem}.hex"] = row[stem] + "\n"
    if check:
        if set(output.iterdir()) != {output / name for name in artifacts}:
            raise ValueError("Output file list differs from the regenerated plan")
        for name, expected in artifacts.items():
            file = output / name
            if file.is_symlink() or file.read_bytes() != expected.encode():
                raise ValueError(f"Output mismatch for {name}")
    replay(code, roots)
    if not check:
        output.mkdir(parents=True, exist_ok=False)
        for name, data in artifacts.items():
            (output / name).write_text(data)
    return config


def build():
    lake_build.build("Hence.Proof.Bundle", "Hence.IR.Auto.CallTargets")


def scope(config):
    return ("all invocation sequences rooted in the plan, including failed exits"
            if config["closed"] else "supported histories only, execution assumed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--check", action="store_true", help="recompute and compare an existing output")
    args = parser.parse_args()
    build()
    try:
        result = generate(args.manifest, args.output, args.check)
    except (ValueError, OSError) as exc:
        raise SystemExit(str(exc)) from exc
    print(f"Certified {len(result['items'])} creations, {len(result['links'])} declared links, "
          f"{result['total']} deployment gas")
    print("Execution coverage  " + scope(result))


if __name__ == "__main__":
    main()
