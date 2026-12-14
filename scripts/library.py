"""Compile and certify all binary pure methods of a library together."""
from dataclasses import dataclass
import hashlib
import json
import subprocess
import re

import binary_source
import formula
import inline
import library_branch
import library_fast
import library_hash
from library_path import fail, indent, success, tick
import prove
import verify


@dataclass
class Method:
    key: str
    selector: int
    plain: bool
    fragment: bytes
    fee: int
    peak: int
    proof: str
    offset: int = 0
    success: int = 0
    failure: int = 0


def plan(name, source, folder, *, compact=False):
    search = folder / "Proposal.lean"
    search.write_text(f"""import FormalEVM.DSL.BinarySource
import FormalEVM.IR.Formula

open FormalEVM
{formula.BYTES}

def main : IO Unit := do
{binary_source.load(source)}
  for m in c.methods do
    let some (_,p) := IR.Formula.propose {{c with methods := [m]}}
      | throw (IO.userError ("unsupported library method " ++ m.name))
    let sig := EVM.methodID m.toSignature.canonical
    IO.println ("ROW " ++ m.name ++ " " ++ toString sig ++ " " ++ toString p.checked ++
      " " ++ bytes (IR.emit p.ops) ++ " " ++ p.hint)
""")
    rows = []
    for line in formula.lean("--run", search).splitlines():
        if not line.startswith("ROW "):
            continue
        _, key, selector, checked, ops, hint = line.split(" ", 5)
        if not re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", key):
            raise ValueError("Unsupported method name")
        plain = checked == "false"
        hint = ("InRange.finish " if plain else "") + hint
        index = len(rows)
        ns = f"{name}.F{index}"
        fragment, fee, peak, proof = inline.render(ns, bytes.fromhex(ops), plain, hint,
                                                   tight=True, optimize=True, compact_sub=compact)
        header = f"""namespace FormalEVM.Certificates.{ns}
def method := Examples.{name}.methods[{index}]'(by decide +kernel)
end FormalEVM.Certificates.{ns}
"""
        rows.append(Method(key, int(selector), plain, fragment, fee, peak, header+proof))
    if not rows or len({m.selector for m in rows}) != len(rows):
        raise ValueError("A nonempty library needs distinct selectors")
    return rows


def layout(rows):
    reject = 20 + 10 * len(rows)
    if reject > 255:
        raise ValueError("Library exceeds the short jump layout")
    rt = bytearray.fromhex("60443610341760")
    rt.extend([reject, 0x57])
    rt.extend(bytes.fromhex("6024356004355f3560e01c"))
    assert len(rt) == 20
    bodies = bytearray.fromhex("5b5f5ffd")
    for j, m in enumerate(rows):
        m.offset = reject + len(bodies)
        rt.extend([0x80, 0x63, *m.selector.to_bytes(4, "big"), 0x14, 0x60, m.offset, 0x57])
        bodies.extend([0x5b, 0x50])
        bodies.extend(m.fragment)
        fee = 49 + 22*(j+1) + 3 + m.fee
        if not m.plain:
            bodies.extend([0x60, reject, 0x57])
            fee += 13
            m.failure = fee + 5
        bodies.extend(bytes.fromhex("5f5260205ff3"))
        m.success = fee + 13
    rt.extend(bodies)
    if len(rt) > 255:
        raise ValueError("Library exceeds the short jump layout")
    return bytes(rt), initcode(rt), reject


def initcode(rt):
    return bytes([0x34, 0x60, 13, 0x57, 0x60, len(rt), 0x80, 0x60, 17, 0x5f,
                  0x39, 0x5f, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd]) + rt


def body(m, j, reject):
    start = m.offset+2
    end = start + len(m.fragment)
    values = "v" if m.plain else "bad,v"
    entry = f"""theorem body{j} (i : Input) :
    Runs rt i ⟨{m.offset},[read 4 i.data,x i,y i],[]⟩ {49+22*(j+1)} (charge row{j} i) := by
  {tick(start-1, "read 4 i.data,x i,y i", 1)}
  {tick(start, "x i,y i", 2)}
  obtain ⟨{values},good,path⟩ := F{j}.inlined.execute (x i) (y i) (xWord i) (yWord i)
    (rt.take {start}) (rt.drop {end}) [] i [] (by decide)
  have segment : Path rt i ⟨{start},[x i,y i],[]⟩ {m.fee} ⟨{end},[{values}],[]⟩ := path
  refine Runs.segment segment ?_
  rw [charge_correct (r := row{j}) (i := i) rfl good]
"""
    if m.plain:
        return entry + f"""  rw [ite_eq_left rfl]
  {indent(success(end))}
"""
    return entry + f"""  {tick(end+2, f'{reject},bad,v')}
  have edge : step rt i ⟨{end+2},[{reject},bad,v],[]⟩ =
      if bad = 0 then .next 10 ⟨{end+3},[v],[]⟩ else .next 10 ⟨{reject},[v],[]⟩ := rfl
  split
  next h =>
    rw [ite_eq_left h] at edge
    refine Runs.next edge (by simp) ?_
    {indent(success(end+3),4)}
  next h =>
    rw [ite_eq_right h] at edge
    refine Runs.next edge (by simp) ?_
    {indent(fail(reject, 'v'),4)}
"""



def arm(m, j):
    pc = 20 + 10*j
    stack = "read 4 i.data,x i,y i"
    flag = f"flag (row{j}.id = read 4 i.data)"
    return f"""{tick(pc+1, "read 4 i.data,"+stack)}
  refine Runs.next (push{j} i [{stack.split(",",1)[0]},{stack}]) (by simp) ?_
  {tick(pc+7, flag+","+stack)}
  {tick(pc+9, f"{m.offset},"+flag+","+stack)}
  refine Runs.choose (r := row{j})
    (f := fun k => ⟨{pc+9},[{m.offset},k,{stack}],[]⟩)
    (toPC := ⟨{m.offset},[{stack}],[]⟩) (skip := ⟨{pc+10},[{stack}],[]⟩)
    (fun k => rfl) (by simp) (body{j} i) ?_"""


def dispatch(rows, reject, unknown, *, legacy=False):
    gate = "i.value ||| flag (i.data.length < 68)"
    cases = "\n  ".join(arm(m,j) for j,m in enumerate(rows))
    current = f"""theorem current (i : Input) :
    Runs rt i {{}} 0 (invoice rows (fun _ => 31) (fun _ => {unknown}) i) := by
"""
    # The invalid-input proof needs no information about any method. Keeping
    # the rows abstract here avoids kernel reduction of every formula and
    # its parser while proving the frame's nonpayable/short-calldata check.
    # The legacy rendering is used only to recognize previously pinned peers.
    check = current if legacy else f"""theorem checkHead (i : Input) (rs : List Row)
    (proceed : Runs rt i ⟨9,[],[]⟩ 26 (due rs {unknown} i)) :
    Runs rt i {{}} 0 (invoice rs (fun _ => 31) (fun _ => {unknown}) i) := by
"""
    resume = "" if legacy else f"""  exact proceed

{current}  refine checkHead i rows ?_
"""
    return f"""{check}  {tick(2,"68")}
  {tick(3,"i.data.length,68",2)}
  {tick(4,"flag (i.data.length < 68)")}
  {tick(5,"i.value,flag (i.data.length < 68)",2)}
  {tick(6,gate)}
  {tick(8,f"{reject},"+gate)}
  have edge : step rt i ⟨8,[{reject},{gate}],[]⟩ =
      if {gate} = 0 then .next 10 ⟨9,[],[]⟩ else .next 10 ⟨{reject},[],[]⟩ := rfl
  simp only [LibraryABI.test] at edge
  by_cases invalid : ¬ allowed i
  · rw [ite_eq_right invalid] at edge
    rw [invoice,ite_eq_right invalid]
    refine Runs.next edge (by simp) ?_
    {indent(fail(reject, ""),4)}
  have valid : allowed i := Classical.byContradiction invalid
  rw [ite_eq_left valid] at edge
  rw [invoice_allowed valid]
  refine Runs.next edge (by simp) ?_
{resume}  {tick(11, '36')}
  {tick(12, 'y i')}
  {tick(14, '4,y i')}
  {tick(15, 'x i,y i')}
  {tick(16, '0,x i,y i',2)}
  {tick(17, 'read 32 i.data,x i,y i')}
  {tick(19, '224,read 32 i.data,x i,y i')}
  {tick(20, 'read 32 i.data >>> 224,x i,y i')}
  rw [selector]

  unfold rows
  {cases}
  rw [due,LibraryABI.find]
  {indent(fail(reject, "read 4 i.data,x i,y i"))}
"""


def render(name, source, rows, rt, init, reject, meter, *, fast=False, relative=False, legacy=False):
    declarations, entries, functions = [], [], []
    for j, m in enumerate(rows):
        declarations.append(f"""def row{j} : Row :=
  ⟨F{j}.method,{m.selector},{m.success},{m.failure},F{j}.fragment,{str(m.plain).lower()},{m.fee},{m.peak}⟩""")
        entries.append(f"""theorem entry{j} : Entry Examples.{name} rows row{j} where
  effect := rfl
  args := rfl
  ret := rfl
  selectorID := by decide +kernel
  identified := rfl
  formula := F{j}.inlined
  relation := Proof.spec (m := F{j}.method) (name := "{m.key}") Examples.{name}.checked
    rfl rfl rfl rfl rfl (by intros; rfl)
""")
        if "routing" in meter:
            continue
        functions.append(body(m,j,reject))
        pc = 21 + 10*j
        functions.append(f"""theorem push{j} (i : Input) (stk : List Nat) :
    step rt i ⟨{pc},stk,[]⟩ = .next 3 ⟨{pc+5},row{j}.id::stk,[]⟩ := by
  have h : read 4 (rt.drop {pc+1}) = row{j}.id := by decide +kernel
  rw [← h]
  rfl
""")
    branch = "invalid" in meter.get("routing", {})
    if branch:
        runtime = library_branch.dispatch(rows, meter["routing"], relative=relative)
        refusal = "invalid refusal"
    elif "routing" in meter:
        emitter, suffix = (library_fast, 15) if fast else (library_hash, 17)
        runtime = emitter.dispatch(rows, meter["routing"], len(rt)-suffix, rt[26] == 3)
        refusal = "refusal refusal"
    else:
        runtime = dispatch(rows, reject, meter['unknown'], legacy=legacy)
        refusal = f"(fun _ => {meter['invalid']}) (fun _ => {meter['unknown']})"
    module = "LibraryBranch" if branch else "LibraryFast" if fast else "LibraryHash"
    return f"""import FormalEVM.Proof.{module}
import FormalEVM.Proof.Relocate
import FormalEVM.Proof.Guarded
import FormalEVM.Proof.Average
import FormalEVM.DSL.BinarySource

{source}
{''.join(m.proof for m in rows)}

namespace FormalEVM.Certificates.{name}
open EVM Proof Proof.LibraryABI
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def rt : Bytes := {list(rt)}
def init : Bytes := {list(init)}

{chr(10).join(declarations)}
def rows := [{','.join('row'+str(j) for j in range(len(rows)))}]

{chr(10).join(entries)}
{prove.boot_proof(len(rt))}

{chr(10).join(functions)}
{runtime}

theorem certified : Certified Examples.{name} init rt {meter['creationIntrinsic']} {meter['deployment']}
    {refusal} rows where
  valid := Examples.{name}.checked
  creation := Deployment.ofBoot (Proof.initSpec Examples.{name}.checked rfl rfl rfl)
    creation (by decide +kernel)
  cover := rfl
  checked := by
    intro r mem
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with {' | '.join(['rfl']*len(rows))}
{chr(10).join(f'    · exact entry{j}' for j in range(len(rows)))}
  actual := fun i gas => (current i).runtime gas

end FormalEVM.Certificates.{name}
"""


def package(body, folder, *, compact=True, fast=True, branch=False, relative=False, legacy=False):
    name = binary_source.name(body)
    source = binary_source.unit(body)
    rows = plan(name, body, folder, compact=compact)
    conditional = library_branch.search(rows) if compact and (branch or relative) else None
    relative = bool(relative and conditional and library_branch.can_reorder(conditional))
    choice = library_hash.search(rows) if compact and not conditional else None
    fast = bool(choice and fast and library_fast.applies(choice))
    if conditional or choice:
        if conditional:
            rt, route = library_branch.layout(conditional, relative=relative)
        else:
            emitter = library_fast if fast else library_hash
            rt, route = emitter.layout(choice)
        init, reject = initcode(rt), None
        policy = {"routing":route}
    else:
        rt, init, reject = layout(rows)
        policy = {"invalid":31, "unknown":54+22*len(rows)}
    base, boot, price = prove.prices(rt, init)
    meter = {"order":[m.key for m in rows], "creationFrame":boot, "creationIntrinsic":base, "deployment":price,
             **policy, "methods":{
                 m.key:{"successFrame":m.success, "revertFrame":m.failure, "selector":m.selector,
                        "plain":m.plain, "inlineGas":m.fee, "inlinePeak":m.peak} for m in rows}}
    return {"Certificate.lean":render(name,source,rows,rt,init,reject,meter,fast=fast,relative=relative,
                                      legacy=legacy),
            "creation.hex":init.hex()+"\n", "runtime.hex":rt.hex()+"\n",
            "meter.json":json.dumps(meter, sort_keys=True, indent=2)+"\n",
            **{f"inline-{m.key}.hex":m.fragment.hex()+"\n" for m in rows}}


obligation = verify.library_obligation


def previous_certificate(source, folder, files, *, compact=True):
    """Recognize only the former linear renderer over identical artifacts."""
    if "routing" in json.loads(files["meter.json"]):
        return None
    old = package(source, folder, compact=compact, legacy=True)
    text = old.pop("Certificate.lean")
    return text if all(files.get(k) == v for k,v in old.items()) else None


def checked(source, folder, *, compact=True, fast=True, branch=False, relative=False):
    files = package(source, folder, compact=compact, fast=fast, branch=branch, relative=relative)
    files["abi.json"] = verify.replay(files, folder, *obligation(source, files))
    meter = json.loads(files["meter.json"])
    print(f"Replayed {len(meter['methods'])} external methods and inline derivations, "
          f"{len(bytes.fromhex(files['runtime.hex']))} B, deployment {meter['deployment']}")
    digests = {key:hashlib.sha256(value.encode()).hexdigest() for key,value in files.items()}
    label = binary_source.name(source) + (" --relative" if relative else "")
    print(f"Replayed {label}. SHA256 " + json.dumps(digests, sort_keys=True))
    return files


def controls(source, files, folder):
    cases = [("spelling", source + "\n", files)]
    meter = json.loads(files["meter.json"])
    method = meter["order"][0]
    for key in ("creation.hex", "runtime.hex", f"inline-{method}.hex"):
        if not files[key].strip():
            continue
        binary = bytearray.fromhex(files[key])
        binary[len(binary)//2] ^= 1
        cases.append((key,source,{**files,key:binary.hex()}))
    for key in ("selector","successFrame","inlineGas","inlinePeak","revertFrame"):
        changed = json.loads(files["meter.json"])
        changed["methods"][method][key] += 1
        cases.append((key,source,{**files,"meter.json":json.dumps(changed)}))
    if "routing" in meter:
        changed = json.loads(files["meter.json"])
        changed["routing"]["refusal"][0] += 1
        cases.append(("refusal",source,{**files,"meter.json":json.dumps(changed)}))
    if "invalid" in meter.get("routing", {}):
        changed = json.loads(files["meter.json"])
        changed["routing"]["invalid"] += 1
        cases.append(("invalid",source,{**files,"meter.json":json.dumps(changed)}))
    if "(x + y) / 2" in source:
        cases.append(("formula",source.replace("(x + y) / 2","(x + y) / 3"),files))

    # Include a successful application in the same import environment. Every
    # negative test then checks a well-typed alternative goal with the same proof.
    header = "import Certificate\nimport FormalEVM.DSL.Json\nset_option maxRecDepth 12000\n"
    blocks = []
    for j,(label,src,package) in enumerate([("original",source,files), *cases]):
        spec, request = obligation(src,package)
        goal = spec[spec.index("namespace FormalEVM.Request"):spec.index("#eval")]
        proof = request.split("Delivery :=",1)[1].split("#print",1)[0].strip()
        ns = f"FormalEVM.TestLibrary{j}"
        goal = goal.replace("FormalEVM.Request",ns)
        proof = proof.replace("FormalEVM.Request",ns)
        assertion = f"example : Delivery := {proof}" if j == 0 else (
            f"example : True := by\n  fail_if_success have altered : Delivery := {proof}\n  trivial")
        blocks.append(f"{goal}\n{assertion}\nend {ns}\n")
    path = folder / "Alterations.lean"
    path.write_text(header + "\n".join(blocks))
    subprocess.run(["lean", "--trust=0", f"--root={folder}", path],
                   cwd=formula.ROOT, env=verify.environment(folder), check=True)
    print(f"Lean rejected {len(cases)} altered deliveries")


if __name__ == "__main__":
    modules = ("FormalEVM.Proof.LibraryHash",)
    conditional = (lambda s, f: checked(s, f, branch=True), "FormalEVM.Proof.LibraryBranch")
    formula.cli(__doc__, *conditional, controls=controls, branch=conditional,
                previous_certificate=previous_certificate,
                relative=(lambda s, f: checked(s, f, relative=True), "FormalEVM.Proof.LibraryBranch"),
                fast=(checked, "FormalEVM.Proof.LibraryFast"),
                standard=(lambda s, f: checked(s,f,compact=False), *modules),
                shift=(lambda s, f: checked(s,f,fast=False), *modules))

