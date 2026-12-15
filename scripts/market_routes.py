"""Replay the gate, jumps and shared tests of routed Market actions."""
from textwrap import indent

import market_trades

MODULE = "FormalEVM.IR.Auto.ServiceRoutes"


def claim(labels):
    return (f"IR.Auto.ServiceRoutes.Certificate raw DSL.Exchange.Full.imports code plan targets "
            f"{labels['receive']} gates readers hops {labels['find']} peerSites")


def boolean(value):
    return str(bool(value)).lower()


def tests(rows):
    return "[" + ", ".join("." + op[5:] if op.startswith("peer.") else
                           ".input .value" if op == "value" else f".input (.{op} {i})"
                           for op, i in rows) + "]"


def limits(rows):
    return "[" + ", ".join(
        f"⟨{boolean(row['bound'] == 'min')}, {boolean(row['strict'])}, "
        f"{boolean(row['slot'] == 2)}, {row['argument']}⟩" for row in rows) + "]"


def generate(plan, code, labels, ops, entry_steps):
    indexes = {r["name"]: i for i, r in enumerate(plan["surface"]["abi"])}
    proof = ["""section
open IR.Auto.ServiceRoutes IR.Auto.ServiceReplay World.Execution
attribute [local irreducible] CheckedPath
set_option linter.unusedSimpArgs false"""]
    names, readers, shared = [], [], {}
    for row in plan["routes"]:
        key = f"hop{len(names)}"
        names.append(key)
        index = indexes[row["name"]]
        readers.append(f"List.getElem_mem (l := readers) (n := {index}) (by decide)")
        side, lookup = row["path"], boolean(row["lookup"])
        transfer = boolean(row["recipient"] is not None)
        lock = labels["acquire_" + row["name"]]
        resume, pricing = labels["route" + side], labels["route" + side + "Pricing"]
        demands = tests(row["shared"])
        path = (side, demands)
        if path not in shared:
            title = f"peerTests{len(shared)}"
            shared[path] = title
            actual = market_trades.block(code, resume, ops, pricing)
            checks, body = market_trades.guarded_steps(title, [(resume, actual)], entry_steps)
            proof.append(f"""{checks}
theorem {title} : sharedPath code {resume} {pricing} reject {demands} := by
  intro d peer recipient m
  simp only [passesAt, Guard.holds, arg]
{body}""")
        pc = lock + 4
        _, span, steps = entry_steps(pc, market_trades.block(code, pc, ops))
        proof.append(f"""def {key} : Hop := ⟨decode{index}, {lookup}, .{side.lower()}, {transfer},
    {demands}, {limits(row['limits'])}, {resume}, {pricing}⟩
theorem {key}_gate : IR.Region.sees code {lock} [.lit 1 1, .op 0x5f, .op 0x5d] = true := by native_decide
theorem {key}_jump : {span} := by native_decide
theorem {key}_entry : EntryPath {key} code reject {labels['find']} where
  check := decode{index}_guarded
  acquire := by
    have g := {key}_gate
    simp only [IR.Region.sees,Bool.and_eq_true,decide_eq_true_eq] at g
    exact ⟨g.1.1,g.1.2,g.2.1,g.2.2.1⟩
  jump := by
    intro d
    simp only [{key},decode{index}, Bool.false_eq_true, ite_false, ite_true]
    have facts := {key}_jump
{indent(steps, '  ')}
    exact ReadPath.refl _
  resume := by rw [destinations]; decide
  guard := {shared[path]}
""")
    cases = " | ".join(["rfl"] * len(names))
    intro = f"""    intro h mem
    simp only [hops, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with {cases}"""
    members = "\n".join(f"    · exact {reader}" for reader in readers)
    paths = "\n".join(f"    · exact {key}_entry" for key in names)
    proof.append(f"""def peerSites : IR.Auto.ServiceRoutes.Sites
  | .input => ({labels['routeInput']}, {labels['routeInputPricing']})
  | .output => ({labels['routeOutput']}, {labels['routeOutputPricing']})
def hops := [{', '.join(names)}]
theorem routed : {claim(labels)} where
  decoded := decoding
  parsed := by native_decide
  connected := by native_decide
  readers := by
{intro}
{members}
  paths := by
{intro}
{paths}
end
""")
    return "\n".join(proof)
