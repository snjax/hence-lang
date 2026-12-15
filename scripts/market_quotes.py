"""Generate byte-level routes for shared service quote routines."""
import json

import segments

MODULE = "FormalEVM.IR.Auto.ServiceQuery"


def claim(labels, *, execution=False):
    kind = "Execution" if execution else "Certificate"
    return (f"IR.Auto.ServiceQuotes.{kind} raw DSL.Exchange.Full.imports code plan targets "
            f"{labels['receive']} gates readers quotes {labels['query']} "
            f"{labels['reply']} {labels['priceExit']}")


def generate(plan, code, labels):
    rows = plan["surface"]["quotes"]
    query, reply, exit_pc = (labels[k] for k in ("query", "reply", "priceExit"))
    proof = ["section\nopen IR.Auto.ServiceQuotes", segments.segment(
        "amount", labels["reserve"], query, "r t", code=code, native_region=True)]
    for index, row in enumerate(rows):
        name, direction, exact = row["name"], row["direction"], row["exact"]
        start, resume = labels[name + ".body"], labels[name + ".price"]
        price = labels[{"input": "priceInput", "output": "priceOutput"}[exact]]
        proof.append(f"def quote{index} : IR.Auto.QuoteReplay.Route := ⟨{json.dumps(name)}, "
                     f".{direction}, .{exact}, ⟨{row['tag']}, {labels[name]}⟩, {resume}, {price}⟩")
        proof.append(segments.segment(f"quoteJump{index}", start, resume, "", code=code, native_region=True))
        proof.append(f"""theorem quoteRoute{index} :
    Routed code plan quote{index} {query} {reply} {exit_pc} where
  member := by decide
  selector := by native_decide
  gate := by native_decide
  path := fun i e s => Storage.join (quoteJump{index} i e s) (amount i e s {resume} {reply})
  resume := by native_decide
""")
    names = ", ".join(f"quote{i}" for i in range(len(rows)))
    cases = " | ".join(["rfl"] * len(rows))
    paths = "\n".join(f"    · exact quoteRoute{i}" for i in range(len(rows)))
    proof.append(f"""def quotes := [{names}]
theorem prices : {claim(labels)} where
  decoded := decoding
  parsed := by native_decide
  query := by native_decide
  paths := by
    intro r h
    simp only [quotes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with {cases}
{paths}
end
""")
    return "\n".join(proof)
