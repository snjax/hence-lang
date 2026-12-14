"""Interleave validation flags with the arguments of short arithmetic blocks.

The public entry point puts its result below the three rejection flags so
the common tail needs no stack shuffles. The independently reusable inline
fragment still accepts two adjacent words. Lean checks both conventions.
"""
import inline
import library_hash
from library_path import tick


# Keys are certified standalone fragments, independent of the method's name.
# The replacement includes the initial SWAP and ends with [error, mismatch,
# env, result]. For a plain average the error word is zero.
BLOCKS = {
    (False, bytes.fromhex("8101908110")): ("add", bytes.fromhex("908301809311")),
    (False, bytes.fromhex("8181039111")): ("sub", bytes.fromhex("908381039311")),
    (False, bytes.fromhex("8190049015")): ("div", bytes.fromhex("908390049215")),
    (True, bytes.fromhex("818116911860011c01")): ("average", bytes.fromhex("92818116911860011c01915f")),
}


def applies(choice):
    slots = choice[-1]
    return all((m.plain, m.fragment) in BLOCKS and (not m.plain or n == 3)
               for n, m in enumerate(slots))


def layout(choice):
    _, gas, _, k, reverse, mode, slots = choice
    rt = bytearray.fromhex("6024356044361034176004355f3560e01c")
    rt.extend(library_hash.jump(k, mode, reverse))
    blocks = [BLOCKS[m.plain, m.fragment][1] for m in slots]
    tail = 76 + 7 + len(blocks[-1])
    refusal = []
    for n, (m, block) in enumerate(zip(slots, blocks, strict=True)):
        m.offset = 28 + 16*n
        assert len(rt) == m.offset
        rt.extend([0x5b, 0x63, *m.selector.to_bytes(4, "big"), 0x18])
        rt.extend(block)
        if n < 3:
            rt.extend([0x60, tail, 0x56])
        m.success = 62 + gas + 10 + m.fee + 5*m.plain + 11*(n < 3) + 32
        refusal.append(m.success-7)
        m.failure = 0 if m.plain else refusal[-1]
    assert len(rt) == tail
    rt.extend([0x5b, 0x17, 0x17, 0x60, tail+11, 0x57, 0x5f, 0x52, 0x59, 0x5f, 0xf3,
               0x5b, 0x5f, 0x5f, 0xfd])
    if reverse:
        refusal.reverse()
    return bytes(rt), {mode: k, "mask": 48, "refusal": refusal}


STACK = "read 4 i.data,x i,env i,y i"


def setup():
    return f"""  {tick(2,"36")}
  {tick(3,"y i")}
  {tick(5,"68,y i")}
  {tick(6,"i.data.length,68,y i",2)}
  {tick(7,"flag (i.data.length < 68),y i")}
  {tick(8,"i.value,flag (i.data.length < 68),y i",2)}
  {tick(9,"env i,y i")}
  {tick(11,"4,env i,y i")}
  {tick(12,"x i,env i,y i")}
  {tick(13,"0,x i,env i,y i",2)}
  {tick(14,"read 32 i.data,x i,env i,y i")}
  {tick(16,"224,read 32 i.data,x i,env i,y i")}
  {tick(17,"read 32 i.data >>> 224,x i,env i,y i")}"""


def finish(pc):
    guard = "(bad ||| mismatch) ||| env i"
    return f"""theorem finish (i : Input) (fee bad v mismatch : Nat) :
    Runs rt i ⟨{pc},[bad,mismatch,env i,v],[]⟩ fee
      (if {guard} = 0 then ⟨fee+32,false,write 32 v⟩ else ⟨fee+25,true,[]⟩) := by
  {tick(pc+1, 'bad,mismatch,env i,v', 1)}
  {tick(pc+2, 'bad ||| mismatch,env i,v')}
  {tick(pc+3, guard+',v')}
{library_hash.finish_end(pc+3,guard)}"""


def body(m, j, k, tail, reverse, fee):
    pc = m.offset
    path = library_hash.body_head(j, k, 76-pc if reverse else pc-28, pc, STACK, fee)
    proof, block = BLOCKS[m.plain, m.fragment]
    mismatch = f"(row{j}.id ^^^ read 4 i.data)"
    stack = [mismatch, "(x i)", "(env i)", "(y i)"]
    pc += 7
    lines = [tick(pc, ",".join(stack))]
    for data in inline.decode(block):
        op = data[0]
        pc += len(data)
        if 0x80 <= op <= 0x8f:
            stack.insert(0, stack[op-0x80])
        elif 0x90 <= op <= 0x9f:
            n = op-0x8f
            stack[0], stack[n] = stack[n], stack[0]
        elif 0x5f <= op <= 0x7f:
            stack.insert(0, str(int.from_bytes(data[1:], "big")))
        elif op == 0x15:
            stack[0] = f"(flag ({stack[0]} = 0))"
        else:
            stack.insert(0, inline.binary(op, stack.pop(0), stack.pop(0)))
        lines.append(tick(pc, ",".join(stack), {4: 5, 0x5f: 2}.get(op, 3)))
    bad, check, env, result = stack
    assert check == mismatch and env == "(env i)"
    if pc != tail:
        lines += [tick(pc+2, f"{tail},"+",".join(stack)), tick(tail, ",".join(stack), 8)]
    price = "by intro h; exact absurd rfl h" if m.plain else "by intro; unfold refusal cost; rw [h]; rfl"
    steps = "\n  ".join(lines)
    return path + f"""  {steps}
  have target : slot {k} rows (tag {k} (read 4 i.data)) = some row{j} := by rw [h]; rfl
  have good := Fast.{proof} F{j}.inlined i
  rw [fused (p := refusal) complete target entry{j}.identified entry{j}.ret good ({price}), Fast.flags]
  have refuse : refusal i = {m.success-7} := by unfold refusal cost; rw [h]; rfl
  rw [refuse]
  exact finish i {m.success-32} {bad} {result} {mismatch}
"""


def dispatch(rows, route, tail, reverse):
    return library_hash.dispatch(rows, route, tail, reverse, stack=STACK, setup=setup,
                                 body=body, finish=finish)
