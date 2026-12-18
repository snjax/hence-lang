"""Relink the Flash profile for the first three CREATEs of a local Cancun chain."""
import argparse
import json
import os
from pathlib import Path
import re
import sys
import tempfile

import allowance
import fixed_supply as fixed
import segments

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "backend"))
from generate import Image, lean_module, push

SENDER = 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
POOL = 0x5fbdb2315678afecb367f032d93f642f64180aa3
TOKEN = 0xe7f1725e7734ce288f8367e1bb143e90bb3f0512
CLIENT = 0x9fe46736679d2d9a65f0992f2272de9f3c7fa6e0
SITES = {30: TOKEN, 256: POOL}
PACKAGE = "LandedFlash"
FILES = {"Code": "Flash", "ClientCode": "Flash.Client"}
PATHS = {"EntryPaths": "entry", "CallPaths": "calls", "LoanPaths": "loan",
         "ClientPaths": "client"}
# Only PC references in handwritten lemmas. Generated paths get their PCs from
# the labelled fragment specs. Distinguish PCs from gas prices and operands.
PC = {
    "Tail": [177],
    "ClientBranch": [52, 81, 110, 118, 121], "ClientCall": [48, 76, 105],
    "ClientProbe": [52], "ClientSteps": [18, 27, 28, 52, 53, 81, 82, 110, 117, 118, 121],
    "Inactive": [49, 118], "Borrower": [211, 351], "Collect": [142],
    "Commit": [372, 430, 431, 435, 436, 443, 454], "FundLive": [211, 294],
    "Funding": [165, 174, 179, 211, 228, 249, 294], "Hook": [179, 294, 302, 303, 304, 305, 351, 357, 358],
    "InvokeLive": [351], "Repay": [158, 160, 161, 164],
    "Resolution": [211, 372, 436], "ResolveLive": [211, 372],
    "Response": [142, 201, 278, 335],
    "Settlement": [372, 385, 387, 391, 427, 428, 430, 435, 443, 454],
}


def number(text, changes):
    return re.sub(r"(?<![\w^])\d+\b(?!\^)",
                  lambda m: str(changes.get(int(m[0]), m[0])), text)


def original(kind):
    return bytes.fromhex((ROOT / f"backend/{kind}.hex").read_text().strip().removeprefix("0x"))


def runtime(kind):
    raw = original(kind + ".runtime")
    positions = list(range(len(raw) + 1))
    # The only literal 30 and 256 PUSH operands in this profile are sites.
    for _ in range(8):
        code = bytearray()
        layout = positions.copy()
        pc = 0
        while pc < len(raw):
            op = raw[pc]
            size = op - 0x5f if 0x60 <= op <= 0x7f else 0
            end = pc + 1 + size
            layout[pc:end] = range(len(code), len(code) + size + 1)
            if not size:
                code.append(op)
            else:
                arg = int.from_bytes(raw[pc+1:end], "big")
                if end < len(raw) and raw[end] in (0x56, 0x57):
                    if arg >= len(raw) or raw[arg] != 0x5b:
                        raise ValueError(f"Malformed static jump target {arg}")
                    code.extend(push(positions[arg]))
                else:
                    code.extend(push(SITES.get(arg, arg)))
            pc = end
        layout[-1] = len(code)
        if layout == positions:
            return bytes(code), positions
        positions = layout
    raise ValueError("Runtime layout did not converge")


def prefix(size, grant=None):
    image = Image()
    image.emit("VALUE @reject JUMPI")
    if grant:
        image.emit(f"0x095ea7b3 0 STORE {POOL} 32 STORE")
        image.emit("31 64 STORE" if grant == "fixed" else "32 286 64 CODECOPY")
        image.emit(f"0 0 68 28 0 {TOKEN} 30000 CALL ISZERO @reject JUMPI")
    image.emit(f"{size} DUP1 @runtime 0 CODECOPY 0 RETURN reject: DEST 0 0 REVERT runtime:")
    return image.link()


def data_cost(code):
    return sum(16 if x else 4 for x in code)


def base(code):
    return 53000 + 2 * ((len(code) + 31) // 32) + data_cost(code)


class Profile:
    def __init__(self):
        self.lender, self.lp = runtime("flash")
        self.client, self.cp = runtime("flash_client")
        self.init = prefix(len(self.lender)) + self.lender
        self.plain = prefix(len(self.client)) + self.client
        self.grant = prefix(len(self.client), "fixed") + self.client
        self.loader = prefix(len(self.client), "parameter") + self.client
        sizes = [len(b) for b in (self.lender, self.client, self.grant, self.loader)]
        if sizes != [548, 194, 283, 286]:
            raise ValueError(f"New layout requires updated Flash lemmas: {sizes}")
        # 18 additional gas for three more words copied in each constructor.
        self.pool_cost = base(self.init) + 139 + 200 * len(self.lender)
        self.positive = base(self.loader + bytes(32)) + (70000 - (37326 + 5832 - 65)) + 38800
        self.prices = {
            60562: base(self.init), 151683: self.pool_cost,
            55186: base(self.plain), 79641: base(self.plain) + 73 + 38800,
            55736: base(self.grant), 107019: base(self.grant) + (70000 - 43099) + 38800,
            24400: 38800, 60000: 70000, 27332: 37332, 59932: 69932, 33117: 43099,
            33164: 43164, 27326: 37326, 59926: 69926, 87287: self.positive - 19900,
            107187: self.positive, 107571: self.positive + 384,
        }

    def paths(self, name):
        spec = json.loads((ROOT / f"scripts/flash_{PATHS[name]}.json").read_text())
        code, pc = (self.client, self.cp) if name == "ClientPaths" else (self.lender, self.lp)
        del spec["runtime"]
        for row in spec["fragments"]:
            row[1:3] = [pc[row[1]], pc[row[2]]]
            if len(row) >= 5:
                row[4] = [number(x, SITES) for x in row[4]]
        # Preserve symbolic immediates inside the proof. Reducing the 20-byte
        # read by definitional equality at every intermediate frame is expensive.
        text = segments.render(code=code, **spec)

        def specialize(m):
            header = m[0]
            equalities = []
            for pos in dict.fromkeys(re.findall(r"\(read 20 \(code\.drop (\d+)\)\)", header)):
                start = int(pos)
                addr = int.from_bytes(code[start:start+20], "big")
                read = f"(read 20 (code.drop {pos}))"
                header = header.replace(read, str(addr))
                equalities.append(f"  rw [← show {read} = {addr} by decide +kernel]")
            return "\n".join([header, *equalities])
        return re.sub(r"(?sm)^theorem .*? := by", specialize, text)

    def grant_code(self, text, param):
        header = (self.loader if param else self.grant)[:-len(self.client)]
        text = text.replace("CODECOPY at offset 23", "CODECOPY at offset 42")

        def moved(m):
            i = int(m[1])
            j = i + 18 * (i >= 14) + 19 * (i >= (33 if param else 31)) + int(param and i >= 21)
            return f"⟨{j},"
        text = re.sub(r"⟨(\d+),", moved, text)
        text = text.replace(" 47 ready", " 65 ready").replace("(g := 18)", "(g := 36)")
        text = text.replace("[50,0]", "[88,0]").replace("[48,0]", "[85,0]")
        text = number(text, {**SITES, **self.prices, 122: 194,
                             **({54: 92, 176: 286, 208: 318} if param else {52: 89, 174: 283})})
        for pos, addr in ((12, POOL), (51 if param else 48, TOKEN)):
            if header[pos-1] != 0x73:
                raise ValueError("PUSH20 offset changed")
            offset = pos + 20
            source = "(init n)" if param else "init"
            read = f"EVM.read 20 ({source}.drop {pos})"
            reduction = (f"rw [readPush n {pos} 20 (by decide +kernel)]; decide +kernel"
                         if param else "decide +kernel")
            proof = f"(by rw [← show {read} = {addr} by {reduction}]; rfl)"
            text = re.sub(f"(⟨{offset},.*?⟩\\) )rfl", lambda m: m[1] + proof, text)
        return re.sub(r"(?s)(def (?:init|loader) : Bytes := )\[.*?\] \+\+ Client.code",
                      lambda m: m[1] + str(list(header)) + " ++ Client.code", text)

    def adapt(self, file, text):
        name = file.stem
        param = file.parent.name == "Allowance"
        if name in FILES and not param:
            args = ((self.client, self.plain, self.cp[118]) if name == "ClientCode" else
                    (self.lender, self.init, self.lp[72]))
            return lean_module(FILES[name], *args)
        if name in PATHS:
            return self.paths(name)
        if name == "GrantCode" or (param and name == "Code"):
            return self.grant_code(text, param)
        changes = {**SITES, **self.prices}
        # 20 denotes the default client only in these modules. Elsewhere
        # it may be a byte count, a PC or the allowance after a payment.
        if name in {"ClientSite", "Creation", "Entry", "Implements", "Inactive", "Isolation"}:
            changes[20] = CLIENT
        if name == "GrantAddress":
            text = re.sub(r"/-- Specialization to the sites.*?-/",
                          "/-- Deployment at the three sites certified in Located. -/", text, flags=re.S)
        if name in PC:
            pc = self.cp if name.startswith("Client") or name == "Inactive" else self.lp
            changes.update({i: pc[i] for i in PC[name]})
        if name == "Deployment":
            changes.update({106: 124, 121: 139, 40: 58, 55: 73})
        if name == "GrantRun":
            changes.update({34: 71, 35: 72, 47: 65})
        if param and name in {"Run", "Boot"}:
            changes.update({36: 74, 37: 75, 47: 65})
        if param and name == "Boot":
            text = text.replace("rw [Grant.price.2.2.2]", "rw [Grant.price.2.2.2]\n    have low := (replyGas_bound n).1")
        if param and name == "Cost":
            changes.update({2756: data_cost(self.loader), 55898: base(self.loader + bytes(32))})
            text = text.replace("words 208 = 7", "words 318 = 10")
        text = number(text, changes)
        if name == "SendLive":
            text = "import LandedFlash.Bridge\n" + text
        if name == "Repay":
            text = text.replace("import FormalEVM.V1.Children", "import LandedFlash.Bridge")
        text = text.replace("V1.Child ", "V1.ChildHere ").replace(".Admitted ", ".AdmittedHere ")
        text = text.replace("info.effect yes", "info.effectHere yes")
        text = text.replace("cert.budget pool", "cert.budgetAt pool (by decide)")
        return text.replace("cert.budget (t := t) pool", "cert.budgetAt (t := t) pool (by decide)")


def imports(text):
    return re.sub(r"(?m)^import FormalEVM\.(?=Flash\.|DSL\.Examples\.Flash|World\.Examples\.FlashWire)",
                  "import LandedFlash.", text)


def bridge():
    text = (ROOT / "FormalEVM/V1/Children.lean").read_text()
    site = text[text.index("namespace Site"):text.index("namespace Order")]
    site = site.replace("Admitted", "AdmittedHere").replace("Result.effect", "Result.effectHere")
    return number("""import FormalEVM.V1.Children
namespace FormalEVM.V1
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 550000

def ChildHere (s : DSL.State) (name : String) (args : List Nat) (next : DSL.State) : Prop :=
  ∃ events, DSL.Examples.Token.admits name {args,sender := 256,read := s} []
    {result := .success 1,trace := events} next

""" + site + "end FormalEVM.V1\n", SITES)


def generate(folder, files=None):
    p = Profile()
    modules = folder / PACKAGE
    modules.mkdir(parents=True, exist_ok=True)
    (modules / "Bridge.lean").write_text(bridge())
    src = ROOT / "FormalEVM"
    sources = [src / "DSL/Examples/Flash.lean", src / "World/Examples/FlashWire.lean"]
    for file in sources + sorted((src / "Flash").rglob("*.lean")):
        out = modules / file.relative_to(src)
        out.parent.mkdir(exist_ok=True, parents=True)
        out.write_text(imports(p.adapt(file, file.read_text())))
    (folder / "lean-toolchain").write_text((ROOT / "lean-toolchain").read_text())
    (folder / "lakefile.toml").write_text(f"""name = "landed-flash"
defaultTargets = ["{PACKAGE}"]
[[lean_lib]]
name = "{PACKAGE}"
[[require]]
name = "formal-evm"
path = {json.dumps(os.path.relpath(ROOT, folder))}
""")
    (modules / "Located.lean").write_text(fixed_statement(p))
    if files is None:
        files = artifacts(p, allowance.inputs(ROOT / "examples/flash/allowance.json"))
    for name, contents in files.items():
        (folder / name).write_text(contents)


ROOTS = {"FormalEVM.Flash.implements", *("FormalEVM.Flash.Allowance." + t for t in
         ("sites", "dependencies", "located", "certify", "delivered"))}


def fixed_statement(p):
    template = (ROOT / "scripts/LandedFlash.lean.in").read_text()
    return template.replace("@POOL@", hex(POOL)).replace("@TOKEN@", hex(TOKEN)).replace(
        "@COST@", str(p.pool_cost))


def frames(x, y, requests):
    def invocation(target, gas, selector, address, amount):
        data = bytes.fromhex(selector) + address.to_bytes(32, "big") + amount.to_bytes(32, "big")
        return [SENDER, target, target, 0, 0, gas, *data]
    return [invocation(TOKEN, 34500, "a9059cbb", POOL, x),
            invocation(TOKEN, 34500, "a9059cbb", CLIENT, y),
            *(invocation(POOL, 165000, "185cc751", CLIENT, n) for n in requests)]


def source_plans(sources):
    """Preflight in Lean using immutable snapshots. Only byte arrays enter the parser."""
    if any(len(raw) > 4096 for raw in sources):
        raise ValueError("Flash project exceeds 4096 bytes")
    fixed.run(ROOT, "build", "FormalEVM.DSL.FlashSource", "FormalEVM.Flash.ClientSpec")
    with tempfile.TemporaryDirectory() as tmp:
        paths = [Path(tmp) / f"plan{i}.fem" for i in range(len(sources))]
        for path, raw in zip(paths, sources):
            path.write_bytes(raw)
        args = map(str, [SENDER, POOL, TOKEN, CLIENT, *paths])
        lines = fixed.run(ROOT, "env", "lean", "--run", "scripts/FlashSource.lean", *args).splitlines()
    if len(lines) != len(sources):
        raise ValueError("Invalid Flash preflight result")
    return lines


def request(path):
    """The JSON scenario remains available for the prelinked profile."""
    if path.suffix != ".fem":
        return allowance.inputs(path), None
    with path.open("rb") as f:
        source = f.read(4097)
    line, = source_plans([source])
    if not line.startswith("ok "):
        raise ValueError(line)
    n, x, y, *amounts = map(int, line.split()[1:])
    case = n, x, y, amounts
    allowance.validate(*case)
    return case, source


def certificate(images, scenario, source=None):
    # These exact wire images and amounts appear in the kernel-checked goal.
    n, x, y, requests = (scenario[k] for k in ("allowance", "pool", "borrower", "amounts"))
    pool, token, borrower = scenario["deployments"]
    records = ",\n      ".join(
        f'({str(row["success"]).lower()}, ⟨{row["pool"]}, {row["borrower"]}, '
        f'{row["allowance"]}, {row["fees"]}⟩)' for row in scenario["receipts"])

    def literal(filename):
        return str(list(images[filename]))
    imports = "import LandedFlash.Flash.Tail\nimport LandedFlash.Flash.Policy\n"
    window = ""
    spec = "TailIndependent Flash.code ∧\n    PolicySpec Flash.code DSL.Examples.Flash.windows ∧\n    "
    spec += "World.Execution.WriteSet.Confined Flash.code [0] ∧\n    "
    proof = "tails,policy,confined,"
    if source is not None:
        imports += "import FormalEVM.DSL.FlashSource\nimport LandedFlash.Flash.Isolation\n"
        window = (ROOT / "scripts/FlashWindow.lean.in").read_text().replace(
            "@POOL@", pool["address"]).replace("@CLIENT@", borrower["address"]) + "\n"
        spec = f"""DSL.FlashSource.Translation {list(source)}
      [{pool["address"]},{token["address"]},{borrower["address"]}]
      ⟨{scenario["sender"]},0,{n},{x},{y},{requests}⟩ DSL.Examples.Flash DSL.Examples.FlashClient ∧
    DSL.Examples.Flash.windows = [⟨"repay","flash"⟩] ∧
    WindowSpec Flash.code Client.code ∧
    """
        proof = "⟨by decide +kernel⟩,rfl,guarded,"
    return f"""{imports}import LandedFlash.Located

namespace FormalEVM.Flash.Allowance
set_option maxRecDepth 28000
set_option maxHeartbeats 8000000

{window}theorem delivered :
    {spec}EVM.Create.Sequence {scenario["sender"]} 0
      {pool["address"]} {token["address"]} {borrower["address"]} ∧
    Anvil.sender = {scenario["sender"]} ∧
    Flash.init = {literal("lender.creation")} ∧
    Flash.code = {literal("lender.runtime")} ∧
    Token.init = {literal("token.creation")} ∧
    Token.code = {literal("token.runtime")} ∧
    init {n} = {literal("borrower.creation")} ∧
    Client.code = {literal("borrower.runtime")} ∧
    (∃ s, Anvil.lender.deploy Flash.init (EVM.Create.address Anvil.sender 0).val =
      .created Flash.code s {pool["gas"]}) ∧
    (∃ t, Anvil.asset.deploy Token.init (EVM.Create.address Anvil.sender 1).val =
      .created Token.code t {token["gas"]}) ∧
    (frames {x} {y} {requests}).map wire = {frames(x, y, requests)} ∧
    Located {n} {x} {y} {requests} {borrower["gas"]}
      [{records}] := by
  refine ⟨{proof}sites,rfl,rfl,rfl,rfl,rfl,by decide +kernel,rfl,dependencies.1,dependencies.2,by decide +kernel,
    located (image := init {n}) (certify ?_ ?_ ?_ rfl ?_ ?_)⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [price]
    decide +kernel
  · decide +kernel

end FormalEVM.Flash.Allowance

""" + "".join(f"#print axioms {r}\n" for r in sorted(ROOTS))


def artifacts(p, case, source=None):
    n, x, y, requests = case
    allowance.validate(*case)
    arg = n.to_bytes(32, "big")
    images = {
        "lender.creation": p.init, "lender.runtime": p.lender,
        "token.creation": original("token.creation"), "token.runtime": original("token.runtime"),
        "borrower.creation": p.loader + arg, "borrower.runtime": p.client,
    }
    bill = p.positive + (12 * (32 - arg.count(0)) if n else -19900)
    sites = [(POOL, p.pool_cost), (TOKEN, 231713), (CLIENT, bill)]
    scenario = dict(sender=hex(SENDER), deployments=[dict(address=hex(a), gas=g) for a, g in sites],
                    allowance=n, pool=x, borrower=y, amounts=requests, receipts=allowance.forecast(*case))
    archive = {"project.fem": source.decode("ascii")} if source is not None else {}
    return {**archive, **{f"{key}.hex": image.hex() + "\n" for key, image in images.items()},
            "scenario.json": json.dumps(scenario, sort_keys=True, indent=2) + "\n",
            "LandedFlash.lean": certificate(images, scenario, source)}


def verify_outputs(directory, files):
    if directory.is_symlink() or set(files) != {p.name for p in directory.iterdir()}:
        raise ValueError("Unexpected files in Flash package")
    for name, text in files.items():
        path = directory / name
        if path.is_symlink() or not path.is_file() or path.read_bytes() != text.encode():
            raise ValueError("Flash artifact does not match the requested deployment: " + name)


def checked(folder, case, check=None, source=None):
    files = artifacts(Profile(), case, source)
    if check:
        verify_outputs(check, files)
    # Never load modules or execute build scripts supplied in a submitted directory.
    generate(folder, files)
    modules = {PACKAGE} | {".".join(f.relative_to(folder).with_suffix("").parts)
                           for f in (folder / PACKAGE).rglob("*.lean")}
    print(f"Building {len(modules)} Flash modules in {folder}", flush=True)
    fixed.run(folder, "build")
    out = fixed.run(folder, "env", "lean", "--trust=0", "LandedFlash.lean")
    audit = dict(re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", out, re.M))
    audit.update({r: "" for r in re.findall(
        r"^'([^']+)' does not depend on any axioms$", out, re.M)})
    if set(audit) != ROOTS or any(a and set(a.split(", ")) - allowance.verify.ALLOWED
                                 for a in audit.values()):
        raise ValueError("Unexpected axiom dependencies or theorem names\n" + out)
    print(f"Audited {len(audit)} roots. Replaying {PACKAGE}.", flush=True)
    replay = fixed.run(folder, "env", "leanchecker", "-v", PACKAGE)
    seen = re.findall(r"^replaying (\S+)$", replay, re.M)
    if sorted(modules) != sorted(seen):
        raise ValueError(f"Wrong replay coverage: {seen}")
    if check:
        verify_outputs(check, files)
    print(f"Replayed {len(seen)} modules.", flush=True)
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scenario", type=Path, help="full .fem project or a JSON allowance scenario")
    parser.add_argument("--project", type=Path, help="keep generated Lean package in a new directory")
    target = parser.add_mutually_exclusive_group()
    target.add_argument("--out", type=Path, help="write compact checked Flash artifacts")
    target.add_argument("--check", type=Path, help="compare with a clean build in a trusted checkout")
    args = parser.parse_args()
    case, source = request(args.scenario)
    if args.project:
        args.project.mkdir(parents=True)
        files = checked(args.project.resolve(), case, args.check, source)
    else:
        work = ROOT / ".work"
        work.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            files = checked(Path(tmp), case, args.check, source)
    if args.out:
        args.out.mkdir(parents=True)
        for name, text in files.items():
            (args.out / name).write_text(text)
        verify_outputs(args.out, files)
    print(files["scenario.json"], end="")


if __name__ == "__main__":
    main()
