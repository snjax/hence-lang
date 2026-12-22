"""Verify a pure method or library against a separate byte-exact .hence source."""
import argparse
from concurrent.futures import Future, ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

import binary_source
import lake_build

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / ".work"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def unique(items):
    obj = dict(items)
    if len(obj) != len(items):
        raise ValueError("Duplicate JSON key")
    return obj


def obligation(source, init, runtime, fragment, meter):
    fields = {"selector", "creationFrame", "successFrame", "revertFrame", "creationIntrinsic",
              "deployment", "inlineGas", "inlinePeak"}
    if not isinstance(meter, dict) or set(meter) != fields or not all(
            type(v) is int and v >= 0 for v in meter.values()):
        raise ValueError("Expected an exact selector, prices and stack bound")
    name = binary_source.name(source)
    return f"""import Hence.DSL.BinarySource
import Hence.DSL.Json
import Hence.Proof.Deployment
import Hence.Proof.Substitution

namespace Hence.Request
{binary_source.model(source)}

set_option maxRecDepth 8000

def Delivery : Prop :=
  DSL.BinarySource.Translation target.sourceBytes target ∧
  ∃ name method,
    Proof.Binary target name {meter['selector']} {list(init)} {list(runtime)}
      {meter['creationFrame']} {meter['successFrame']} {meter['revertFrame']} method ∧
    Proof.Deployment.Price target {list(init)} {list(runtime)}
      {meter['creationIntrinsic']} {meter['deployment']} ∧
    Proof.Inline method {list(fragment)} {meter['inlineGas']} {meter['inlinePeak']} ∧
    Proof.Substitution target name {meter['selector']} {list(runtime)} {list(fragment)}
      {meter['successFrame']} {meter['revertFrame']} {meter['inlineGas']} {meter['inlinePeak']}

def exportABI : IO Unit := IO.println ("ABI " ++ (DSL.abiJson target.abi).compress)
#eval exportABI

end Hence.Request
""", f"""import Expected
import Certificate

theorem Hence.Request.delivered : Hence.Request.Delivery := by
  refine Hence.DSL.BinarySource.exactSource Hence.Request.target.sourceBytes
    Hence.Examples.{name}.translated ?_ ?_
  decide +kernel
  intro translated
  exact ⟨translated, _,_, Hence.Certificates.{name}.certified, Hence.Certificates.{name}.deployment,
    Hence.Certificates.{name}.inlined,
    Hence.Proof.Binary.substitute Hence.Certificates.{name}.certified
      Hence.Certificates.{name}.inlined⟩

#print axioms Hence.Request.delivered
"""


def library_order(meter):
    """Reject unbound prices or duplicate method rows before looking up fragments."""
    if not isinstance(meter, dict):
        raise ValueError("Expected a library meter")
    fields = {"order", "methods", "creationIntrinsic", "creationFrame", "deployment"}
    fields |= {"routing"} if "routing" in meter else {"invalid", "unknown"}
    order, methods = meter.get("order"), meter.get("methods")
    if (set(meter) != fields or not isinstance(methods, dict)
            or not isinstance(order, list) or not order
            or not all(isinstance(k, str) and re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", k) for k in order)
            or len(methods) != len(order) or set(methods) != set(order)):
        raise ValueError("Expected one row per unique library method")
    row = {"selector", "plain", "successFrame", "revertFrame", "inlineGas", "inlinePeak"}
    if any(not isinstance(m, dict) or set(m) != row or type(m["plain"]) is not bool
           for m in methods.values()):
        raise ValueError("Expected exact selector, mode, prices and stack bound per method")
    return order


def library_fields(source, files):
    """Typed inputs to both the standalone and the linked library obligations."""
    name = binary_source.name(source)
    meter = json.loads(files["meter.json"], object_pairs_hook=unique)
    order = library_order(meter)

    def nat(n):
        if type(n) is not int or n < 0:
            raise ValueError("Expected a natural number")
        return n

    def code(key):
        return list(bytes.fromhex(files[key + ".hex"]))

    if "routing" in meter:
        route = meter["routing"]
        if (not isinstance(route, dict) or nat(route.get("mask")) != 48
                or not isinstance(route.get("refusal"), list) or len(route["refusal"]) != 4):
            raise ValueError("Unknown routing policy")
        if set(route) in ({"shift","mask","refusal"}, {"shift","mask","refusal","invalid"}):
            index = f"(.shr {nat(route['shift'])})"
        elif set(route) == {"multiplier","mask","refusal"}:
            index = f"(.mul {nat(route['multiplier'])})"
        else:
            raise ValueError("Unknown selector index")
        cost = f"(Proof.LibraryABI.cost {index} " + " ".join(str(nat(n)) for n in route['refusal']) + ")"
        invalid = f"(fun _ => {nat(route['invalid'])})" if "invalid" in route else cost
        policy = invalid + " " + cost
    else:
        policy = f"(fun _ => {nat(meter['invalid'])}) (fun _ => {nat(meter['unknown'])})"
    rows, names = [], []
    for j, key in enumerate(order):
        m = meter["methods"][key]
        rows.append(f"""⟨target.methods[{j}]'(by decide +kernel),{nat(m['selector'])},
      {nat(m['successFrame'])},{nat(m['revertFrame'])},{code('inline-'+key)},
      {str(m['plain']).lower()},{nat(m['inlineGas'])},{nat(m['inlinePeak'])}⟩""")
        names.append(f'"{key}"')
    translation = f"""DSL.BinarySource.Translation target.sourceBytes target ∧
  (target.methods.map (·.name) = [{','.join(names)}]) ∧
  (∀ i gas, EVM.run {code("creation")} i gas =
    (Proof.boot {code("runtime")} {nat(meter['creationFrame'])} i).settle gas)"""
    peer = f"""target {code("creation")} {code("runtime")}
    {nat(meter['creationIntrinsic'])} {nat(meter['deployment'])}
    {policy} [{','.join(rows)}]"""
    return name, translation, peer


def library_obligation(source, files):
    """Only the source and the artifact fields enter the independent goal."""
    name, translation, peer = library_fields(source, files)
    return f"""import Hence.DSL.BinarySource
import Hence.DSL.Json
import Hence.Proof.LibraryHash

namespace Hence.Request
{binary_source.model(source)}

set_option maxRecDepth 12000

def Delivery : Prop :=
  {translation} ∧
  Proof.LibraryABI.Certified {peer}

def exportABI : IO Unit := IO.println ("ABI " ++ (DSL.abiJson target.abi).compress)
#eval exportABI
end Hence.Request
""", f"""import Expected
import Certificate

set_option maxRecDepth 12000
theorem Hence.Request.delivered : Hence.Request.Delivery :=
  (by
      refine Hence.DSL.BinarySource.exactSource Hence.Request.target.sourceBytes
        Hence.Examples.{name}.translated ?_ ?_
      decide +kernel
      intro translated
      exact ⟨translated, rfl, Hence.Certificates.{name}.creation, Hence.Certificates.{name}.certified⟩)

#print axioms Hence.Request.delivered
"""


def byte_literal(data):
    """Represent exact bytes in Lean without elaborating one term per byte."""
    # EVM.write already specifies the order and the width, including any
    # leading zeros. Bound the size of each Nat and the recursion in write.
    chunks = (data[i:i + 256] for i in range(0, len(data), 256))
    parts = (f"EVM.write {len(chunk)} 0x{chunk.hex()}" for chunk in chunks)
    return " ++ ".join(parts) or "[]"


def native_image(name, data):
    """Render literal big-endian bytes for native image comparisons."""
    return f"def {name} : EVM.Bytes := {byte_literal(data)}\n"


def environment(folder):
    return dict(os.environ, LEAN_PATH=os.pathsep.join(
        [str(folder), str(ROOT / ".lake/build/lib/lean")]))


def compare_abi(package, abi):
    if "abi.json" in package and json.loads(package["abi.json"], object_pairs_hook=unique) != abi:
        raise SystemExit("ABI differs from the independent specification")


def _expected_abi(package, report):
    emitted = re.findall(r"^ABI (.*)$", report, re.M)
    if len(emitted) != 1:
        raise SystemExit("Missing or ambiguous ABI")
    abi = json.loads(emitted[0])
    compare_abi(package, abi)
    return abi


def check(source, package, folder, *, make_obligation=obligation):
    if make_obligation is obligation and "inline.hex" not in package:
        policy = "library-routing" if "routing" in json.loads(package["meter.json"], object_pairs_hook=unique) else "library"
        return replay(package, folder, *library_obligation(source, package), inventory=policy)
    init, runtime, fragment = (bytes.fromhex(package[f"{k}.hex"].strip().removeprefix("0x"))
                               for k in ("creation", "runtime", "inline"))
    if not init or not runtime or not fragment:
        raise ValueError("Empty code")
    meter = json.loads(package["meter.json"], object_pairs_hook=unique)
    expected, binding = make_obligation(source, init, runtime, fragment, meter)
    return replay(package, folder, expected, binding,
                  inventory="binary" if make_obligation is obligation else None)


def _check_modules(env, *modules):
    check = lake_build.read(["leanchecker", "-v", *modules], cwd=ROOT, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    seen = re.findall(r"^replaying (\S+)$", check.stdout, re.M)
    if check.returncode or sorted(seen) != sorted(modules):
        raise SystemExit("Replay failed\n" + check.stdout + check.stderr)


def replay(package, folder, expected, binding, *, trust_audit=None, extensions=(), diagnostics=None,
           extension_diagnostics=None, independent_request=False, inventory=None):
    if inventory is not None:
        import delivery_closure
        expected = delivery_closure.prepare(expected, inventory)
        binding = delivery_closure.instrument(binding, inventory)
    env = environment(folder)
    plugins = ()
    if trust_audit is not None:
        import native_replay
        plugins = native_replay.plugins(inventory, trust_audit)
        env["HENCE_SOLVER_PYTHON"] = sys.executable

    def objects(module):
        return {p: p.read_bytes() for p in folder.glob(f"{module}.olean*")}

    def elaborate(module, text):
        (folder / f"{module}.lean").write_text(text)
        options = plugins if module == "Request" else ()
        proc = lake_build.read(["lean", "--trust=0", *options, f"--root={folder}", "-o",
                                folder / f"{module}.olean", folder / f"{module}.lean"],
                               env=env, cwd=ROOT, capture_output=True, text=True)
        if proc.returncode:
            raise SystemExit(proc.stdout + proc.stderr)
        images = objects(module)
        if folder / f"{module}.olean" not in images:
            raise SystemExit("Replay input changed during verification")
        return proc.stdout, images

    def unchanged(inputs):
        for module, images in inputs.items():
            if images != objects(module):
                raise SystemExit("Replay input changed during verification")

    def check_extension(job, spec_result):
        # The statement depends only on Expected. Its proof also imports
        # Certificate. All three extension modules are rechecked separately.
        prefix, _, proof, request, audit = job
        spec, cert, req = (prefix + m for m in ("Expected", "Certificate", "Request"))
        spec_report, statement = spec_result.result()
        if "abi.json" in package:
            _expected_abi(package, spec_report)
        proof_report, proved = elaborate(cert, proof)
        request_report, delivered = elaborate(req, request)
        _check_modules(env, spec, cert, req)
        _audit(package, audit, spec_report, certificate + "\n" + proof_report, request_report)
        images = {spec: statement, cert: proved, req: delivered}
        return images, request_report if extension_diagnostics is not None else None

    # Materialise once so that both passes also work with generated batches.
    # All workers need disjoint filenames, including the unprefixed base.
    extensions = tuple(extensions)
    if independent_request and extensions:
        raise ValueError("Independent replay requires no extensions")
    prefixes = {prefix for prefix, *_ in extensions}
    if "" in prefixes or len(prefixes) != len(extensions):
        raise ValueError("Duplicate replay module prefix")
    expected_report, statement = elaborate("Expected", expected)

    def statements(pool):
        return [pool.submit(elaborate, prefix + "Expected", spec)
                for prefix, spec, *_ in extensions]

    with ThreadPoolExecutor(max_workers=2 if extensions or independent_request else 1) as pool:
        # Overlap independent statements only while waiting for the producer.
        # Never wait for it while holding a Lake lock.
        specs = None
        if isinstance(package, Future):
            if not package.done():
                specs = statements(pool)
            package = package.result()
        # Reject mismatches before proof work. Successful packages still go
        # through the final audit, including a fresh comparison of the ABI.
        if "abi.json" in package:
            _expected_abi(package, expected_report)
        if specs is None:
            specs = statements(pool)
        # Some generators build the delivery proof solely from Expected.
        # Compile the empty wrapper in parallel, still replaying all modules.
        request = None
        if independent_request:
            if package["Certificate.lean"] != "import Expected\n":
                raise ValueError("Independent replay requires an import-only certificate")
            request = pool.submit(elaborate, "Request", binding)
        certificate, proved = elaborate("Certificate", package["Certificate.lean"])
        before = {"Expected": statement, "Certificate": proved}
        jobs = [pool.submit(check_extension, job, spec)
                for job, spec in zip(extensions, specs, strict=True)]
        # With extensions the pool checks their proofs while leanchecker
        # dispatches all three base modules. Otherwise overlap the first
        # two base checks with the elaboration of the delivery proof.
        replay_inputs = None if jobs else pool.submit(_check_modules, env, *before)
        request_report, delivered = request.result() if request is not None else elaborate("Request", binding)
        if replay_inputs is None:
            _check_modules(env, *before, "Request")
        else:
            _check_modules(env, "Request")
            replay_inputs.result()
        images = {**before, "Request": delivered}
        for job in jobs:
            extension_images, _ = job.result()
            images.update(extension_images)
        unchanged(images)
    if inventory is not None:
        delivery_closure.validate(request_report, inventory)
    result = _audit(package, trust_audit, expected_report, certificate, request_report)
    if diagnostics is not None:
        diagnostics(request_report)
    if extension_diagnostics is not None:
        for job in jobs:
            extension_diagnostics(job.result()[1])
    return result


def delivered_axioms(request_report):
    match = re.findall(r"^'Hence.Request.delivered' depends on axioms: \[([^\]]*)\]$",
                       request_report, re.M)
    if len(match) != 1:
        raise SystemExit("Missing or ambiguous axiom report in delivery proof")
    return {name.strip() for name in match[0].split(",")}


def _audit(package, trust_audit, expected_report, certificate, request_report):
    used = delivered_axioms(request_report)
    if trust_audit is not None:
        trust_audit.collect(used, certificate, request_report)
    elif used - ALLOWED:
        raise SystemExit("Unexpected axioms in delivery proof\n" + request_report)
    abi = _expected_abi(package, expected_report)
    return json.dumps(abi, indent=2, sort_keys=True) + "\n"


def read(folder):
    names = ["creation.hex", "runtime.hex", "meter.json", "Certificate.lean", "abi.json"]
    fields = json.loads((folder / "meter.json").read_bytes(), object_pairs_hook=unique)
    if isinstance(fields, dict) and "methods" in fields:
        names.extend(f"inline-{key}.hex" for key in library_order(fields))
    else:
        names.append("inline.hex")
    return {file: (folder / file).read_text() for file in names}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("package", type=Path)
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        try:
            check(args.source.read_bytes().decode("utf-8"), read(args.package), Path(tmp))
        except (OSError, ValueError) as error:
            raise SystemExit(f"Verification failed: {error}") from error
    print("Verified source, ABI, initcode, runtime, inline bytes and prices. Replayed Expected, Certificate and Request.")


if __name__ == "__main__":
    main()
