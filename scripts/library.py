"""Compile and certify all binary pure methods of a library together."""
from dataclasses import dataclass
import hashlib
import json
import subprocess
import re

import formula
import inline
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
    search.write_text(f"""import FormalEVM.DSL.Syntax
import FormalEVM.IR.Formula

{source}

open FormalEVM
{formula.BYTES}

def main : IO Unit := do
  let c := Examples.{name}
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


def dispatch(rows, reject, unknown):
    gate = "i.value ||| flag (i.data.length < 68)"
    cases = "\n  ".join(arm(m,j) for j,m in enumerate(rows))
    return f"""theorem current (i : Input) :
    Runs rt i {{}} 0 (invoice rows (fun _ => 31) (fun _ => {unknown}) i) := by
  {tick(2,"68")}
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
  {tick(11, '36')}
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


def render(name, source, rows, rt, init, reject, meter, *, fast=False):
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
    if "routing" in meter:
        emitter, suffix = (library_fast, 15) if fast else (library_hash, 17)
        runtime = emitter.dispatch(rows, meter["routing"], len(rt)-suffix, rt[26] == 3)
        refusal = "refusal refusal"
    else:
        runtime = dispatch(rows, reject, meter['unknown'])
        refusal = f"(fun _ => {meter['invalid']}) (fun _ => {meter['unknown']})"
    module = "LibraryFast" if fast else "LibraryHash"
    return f"""import FormalEVM.Proof.{module}
import FormalEVM.Proof.Relocate
import FormalEVM.Proof.Guarded
import FormalEVM.Proof.Average
import FormalEVM.DSL.Syntax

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


def package(body, folder, *, compact=True, fast=True):
    name = re.search(r"^\s*contract\s+([a-zA-Z][a-zA-Z0-9_]*)\s*\{", body, re.M)[1]
    source = formula.unit(body)
    rows = plan(name, source, folder, compact=compact)
    choice = library_hash.search(rows) if compact else None
    fast = bool(choice and fast and library_fast.applies(choice))
    if choice:
        rt, route = (library_fast if fast else library_hash).layout(choice)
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
    return {"Certificate.lean":render(name,source,rows,rt,init,reject,meter,fast=fast),
            "creation.hex":init.hex()+"\n", "runtime.hex":rt.hex()+"\n",
            "meter.json":json.dumps(meter, sort_keys=True, indent=2)+"\n",
            **{f"inline-{m.key}.hex":m.fragment.hex()+"\n" for m in rows}}



def obligation(source, files):
    """Only the source and the artifact fields enter the independent goal."""
    name = re.search(r"^\s*contract\s+([a-zA-Z][a-zA-Z0-9_]*)\s*\{", source, re.M)[1]
    meter = json.loads(files["meter.json"], object_pairs_hook=verify.unique)

    def nat(n):
        if type(n) is not int or n < 0:
            raise ValueError("Expected a natural number")
        return n

    def code(key):
        return list(bytes.fromhex(files[key + ".hex"]))

    if "routing" in meter:
        route = meter["routing"]
        if nat(route["mask"]) != 48 or len(route["refusal"]) != 4:
            raise ValueError("Unknown routing policy")
        if set(route) == {"shift","mask","refusal"}:
            index = f"(.shr {nat(route['shift'])})"
        elif set(route) == {"multiplier","mask","refusal"}:
            index = f"(.mul {nat(route['multiplier'])})"
        else:
            raise ValueError("Unknown selector index")
        cost = f"(Proof.LibraryABI.cost {index} " + " ".join(str(nat(n)) for n in route['refusal']) + ")"
        policy = cost + " " + cost
    else:
        policy = f"(fun _ => {nat(meter['invalid'])}) (fun _ => {nat(meter['unknown'])})"
    rows, names = [], []
    for j, key in enumerate(meter["order"]):
        if not re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", key):
            raise ValueError("Unsupported method")
        m = meter["methods"][key]
        if type(m["plain"]) is not bool:
            raise ValueError("Expected a Boolean")
        rows.append(f"""⟨{name}.methods[{j}]'(by decide +kernel),{nat(m['selector'])},
      {nat(m['successFrame'])},{nat(m['revertFrame'])},{code('inline-'+key)},
      {str(m['plain']).lower()},{nat(m['inlineGas'])},{nat(m['inlinePeak'])}⟩""")
        names.append(f'"{key}"')
    return f"""import FormalEVM.DSL.Syntax
import FormalEVM.DSL.Json
import FormalEVM.Proof.LibraryHash

namespace FormalEVM.Request
open scoped FormalEVM.DSL.Syntax

{source.strip()}

set_option maxRecDepth 12000

def Delivery : Prop :=
  ({name}.methods.map (·.name) = [{','.join(names)}]) ∧
  (∀ i gas, EVM.run {code("creation")} i gas =
    (Proof.boot {code("runtime")} {nat(meter['creationFrame'])} i).settle gas) ∧
  Proof.LibraryABI.Certified {name} {code("creation")} {code("runtime")}
    {nat(meter['creationIntrinsic'])} {nat(meter['deployment'])}
    {policy} [{','.join(rows)}]

#eval IO.println ("ABI " ++ (DSL.abiJson {name}.abi).compress)
end FormalEVM.Request
""", f"""import Expected
import Certificate

set_option maxRecDepth 12000
theorem FormalEVM.Request.delivered : FormalEVM.Request.Delivery :=
  ⟨rfl,FormalEVM.Certificates.{name}.creation,FormalEVM.Certificates.{name}.certified⟩

#print axioms FormalEVM.Request.delivered
"""


def checked(source, folder, *, compact=True, fast=True):
    files = package(source, folder, compact=compact, fast=fast)
    files["abi.json"] = verify.replay(files, folder, *obligation(source, files))
    meter = json.loads(files["meter.json"])
    print(f"Replayed {len(meter['methods'])} external methods and inline derivations, "
          f"{len(bytes.fromhex(files['runtime.hex']))} B, deployment {meter['deployment']}")
    digests = {key:hashlib.sha256(value.encode()).hexdigest() for key,value in files.items()}
    label = re.search(r"^\s*contract\s+(\w+)", source, re.M)[1]
    print(f"Replayed {label}. SHA256 " + json.dumps(digests, sort_keys=True))
    return files


def controls(source, files, folder):
    cases = []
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
    formula.cli(__doc__, checked, "FormalEVM.Proof.LibraryFast", controls=controls,
                standard=(lambda s, f: checked(s,f,compact=False), *modules),
                shift=(lambda s, f: checked(s,f,fast=False), *modules))

