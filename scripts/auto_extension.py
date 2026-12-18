"""Propose paired EVM prefix paths and certify both edges of all body branches."""
from auto_spec import seq


def prefix(code, start, width, tag):
    # A preloaded word is symbolic. It stays below the selector, and is
    # never allowed to guide a branch in this pass. Lean checks all steps.
    pc, stack = 0, []
    for _ in range(235):
        if pc == start:
            return
        if type(pc) is not int or not 0 <= pc < len(code):
            raise ValueError("dispatcher did not reach a method")
        if code.startswith(b"\x5f\x35\x60\xe0\x1c", pc):
            yield "  refine Extension.selector rfl (by omega) hit ?_"
            stack.insert(0, tag)
            pc += 5
            continue
        op = code[pc]
        if op == 0x34:
            yield "  refine Extension.value rfl dec.2.1.1 ?_"
            stack.insert(0, 0)
            pc += 1
            continue
        if op == 0x35:
            off = stack[0]
            if type(off) is not int or off + 32 > width:
                raise ValueError("out-of-bounds preloaded argument")
            yield "  refine Extension.preload rfl (by omega) ?_"
            stack[0] = f"(read 32 (i.data.drop {off}))"
            pc += 1
            continue
        if op == 0x36 and code[pc+1:pc+2] in (b"\x10", b"\x11"):
            gt = code[pc+1] == 0x11
            yield f"  refine Extension.lengthTest (gt := {str(gt).lower()}) rfl rfl (by simp only [Bool.toNat_true, Bool.toNat_false]; omega) ?_"
            stack[0] = int(gt)
            pc += 2
            continue
        before, nxt, gas = seq(stack), pc+1, 3
        if 0x5f <= op <= 0x7f:
            nxt += op - 0x5f
            gas = 2 if op == 0x5f else 3
            stack.insert(0, int.from_bytes(code[pc+1:nxt], "big"))
        elif op == 0x5b:
            gas = 1
        elif 0x80 <= op <= 0x8f:
            stack.insert(0, stack[op-0x80])
        elif op == 0x50:
            gas = 2
            stack.pop(0)
        elif op in (0x56, 0x57):
            gas = 8 if op == 0x56 else 10
            dest = stack.pop(0)
            if op == 0x56 or stack.pop(0):
                nxt = dest
        elif op == 0x15:
            stack[0] = int(stack[0] == 0)
        elif op in (0x02, 0x06, 0x14, 0x16, 0x17, 0x18, 0x1a, 0x1b, 0x1c):
            x, y = stack[:2]
            if type(x) is not int or type(y) is not int:
                raise ValueError("dispatcher consumed a symbolic argument")
            gas = 5 if op in (2, 6) else 3
            # Untrusted hints must keep arithmetic bounded on corrupt plans.
            result = {2: lambda: (x*y) % (1 << 256), 6: lambda: x % y if y else 0,
                      0x14: lambda: int(x == y), 0x16: lambda: x & y,
                      0x17: lambda: x | y, 0x18: lambda: x ^ y,
                      0x1a: lambda: (y >> (8*(31-x))) & 255 if x < 32 else 0,
                      0x1b: lambda: (y << x) % (1 << 256) if x < 256 else 0,
                      0x1c: lambda: y >> x if x < 256 else 0}[op]()
            stack[:2] = [result]
        else:
            raise ValueError(f"unknown dispatcher operation {op:#x}")
        # Avoid expanding a large Nat literal while reducing a symbolic stack.
        fact = "(Proof.Steps.push4 rfl (by decide +kernel))" if op == 0x63 else "rfl"
        yield f"  refine Extension.tick {pc} {nxt} {gas} {before} {seq(stack)} (by decide +kernel) {fact} ?_"
        pc = nxt
    raise ValueError("dispatcher path exceeds step limit")


def certificate(data, image, closed):
    methods = data["ast"]["contract"]["methods"]
    for j, m in enumerate(methods):
        width, start, tag = 4 + 32*len(m["inputs"]), image.starts[j], data["selectors"][j]
        yield f"""
theorem tailBody{j} : TailCheck.check code {width} {len(image.runtime)+1} {start} [] = true := by
  {closed}

theorem suffix{j} (i : Input) (dec : StaticABI.Decodes m{j} i) (bs : Bytes) :
    Extension.Sync code i bs {{}} {{}} := by
  have hit : Region.sig i = {tag} := dec.1.trans (dispatch.selectors .k{j})
  have room : {width} ≤ i.data.length := dec.2.1.2"""
        try:
            path = list(prefix(image.runtime, start, width, tag))
        except (ValueError, IndexError):
            # Malformed hints are never evidence. Keep the failure in Lean
            # alongside the independent dispatcher and bytecode diagnostics.
            yield '  fail "no safe calldata path to method entry"'
        else:
            yield from path
            yield f"  exact Extension.checked room tailBody{j}"
    yield """
theorem transparent : Extension.Transparent spec code := by
  intro m mem i dec bs
  simp only [spec, List.mem_cons, List.not_mem_nil, or_false] at mem"""
    yield "  rcases mem with " + " | ".join("rfl" for _ in methods)
    for j in range(len(methods)):
        yield f"  · exact suffix{j} i dec bs"
