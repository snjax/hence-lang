"""Search a four-way selector layout, retaining the full selector until return."""
from library_path import tick, indent, fail


def search(rows):
    if len(rows) != 4:
        return None
    choices = []
    mixes = [("shift", n, 3) for n in range(1, 27)]
    mixes += [("multiplier", n, 5) for n in range(1, 256)]
    for mode, k, gas in mixes:
        def bucket(m):
            mixed = m.selector >> k if mode == "shift" else k*m.selector
            return (mixed & 48) // 16

        slots = {bucket(m): m for m in rows}
        if len(slots) != 4:
            continue
        for reverse in (False, True):
            order = [slots[3-n if reverse else n] for n in range(4)]
            if any(len(m.fragment) + m.plain > 5 for m in order[:3]):
                continue
            last = order[3]
            size = 76 + 8 + len(last.fragment) + last.plain + 17
            if size <= 255:
                choices.append((size, gas, -last.fee, k, reverse, mode, order))
    return min(choices) if choices else None


def jump(k, mode, reverse):
    return bytes([0x80, 0x60, k, 0x1c if mode == "shift" else 2, 0x60, 48, 0x16, 0x60,
                  76 if reverse else 28, 3 if reverse else 1, 0x56])


def layout(choice):
    size, gas, _, k, reverse, mode, slots = choice
    tail = size-17
    rt = bytearray.fromhex("6044361034176004356024355f3560e01c")
    rt.extend(jump(k, mode, reverse))
    refusal = []
    for n, m in enumerate(slots):
        m.offset = 28 + 16*n
        assert len(rt) <= m.offset
        rt.extend(bytes(m.offset-len(rt)))
        rt.extend([0x5b, 0x63, *m.selector.to_bytes(4, "big"), 0x18, 0x91])
        rt.extend(m.fragment)
        if m.plain:
            rt.append(0x5f)
        if n < 3:
            rt.extend([0x60, tail, 0x56])
        m.success = 62 + gas + 10 + m.fee + 2*m.plain + 11*(n < 3) + 38
        refusal.append(m.success - 7)
        m.failure = 0 if m.plain else refusal[-1]
    assert len(rt) == tail
    rt.extend([0x5b, 0x90, 0x92, 0x17, 0x17, 0x60, tail+13, 0x57,
               0x5f, 0x52, 0x59, 0x5f, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd])
    if reverse:
        refusal.reverse()
    return bytes(rt), {mode:k, "mask":48, "refusal":refusal}



def finish(pc):
    guard = "(env i ||| bad) ||| mismatch"
    return f"""theorem finish (i : Input) (fee bad v mismatch : Nat) :
    Runs rt i ⟨{pc},[bad,v,mismatch,env i],[]⟩ fee
      (if {guard} = 0 then ⟨fee+38,false,write 32 v⟩ else ⟨fee+31,true,[]⟩) := by
  {tick(pc+1, 'bad,v,mismatch,env i', 1)}
  {tick(pc+2, 'v,bad,mismatch,env i')}
  {tick(pc+3, 'env i,bad,mismatch,v')}
  {tick(pc+4, 'env i ||| bad,mismatch,v')}
  {tick(pc+5, guard+',v')}
{finish_end(pc+5,guard)}"""


def finish_end(pc, guard):
    """JUMPI on the combined flag, write one word or revert."""
    return f"""  {tick(pc+2, f'{pc+8},'+guard+',v')}
  have edge : step rt i ⟨{pc+2},[{pc+8},{guard},v],[]⟩ =
      if {guard} = 0 then .next 10 ⟨{pc+3},[v],[]⟩ else .next 10 ⟨{pc+8},[v],[]⟩ := rfl
  split
  next h =>
    rw [ite_eq_left h] at edge
    refine Runs.next edge (by simp) ?_
    {tick(pc+4, "0,v",2)}
    refine Runs.next (g := 6) (t := ⟨{pc+5},[],put [] 0 (write 32 v)⟩) (by
      change Action.next (3+expand [] 0 32) ⟨{pc+5},[],put [] 0 (write 32 v)⟩ = _
      rw [show 3+expand [] 0 32 = 6 by decide +kernel]) (by simp) ?_
    rw [show put [] 0 (write 32 v) = write 32 v from by simp [put,slice]]
    refine Runs.next (g := 2) (t := ⟨{pc+6},[32],write 32 v⟩) (by
      change Action.next 2 ⟨{pc+6},[32*words (write 32 v).length],write 32 v⟩ = _
      simp [words]) (by simp) ?_
    {tick(pc+7, '0,32', 2, 'write 32 v')}
    exact Runs.stop (g := 0) (rev := false) (data := write 32 v) (by
      change Action.halt (expand (write 32 v) 0 32) false (slice (write 32 v) 0 32) = _
      simp [slice,expand,List.take_of_length_le])
  next h =>
    rw [ite_eq_right h] at edge
    refine Runs.next edge (by simp) ?_
    {indent(fail(pc+8,'v'),4)}
"""


STACK = "read 4 i.data,y i,x i,env i"


def body_head(j, k, tag, pc, stack, fee):
    return f"""theorem push{j} (i : Input) (stk : List Nat) :
    step rt i ⟨{pc+1},stk,[]⟩ = .next 3 ⟨{pc+6},row{j}.id::stk,[]⟩ := by
  have h : read 4 (rt.drop {pc+2}) = row{j}.id := by decide +kernel
  rw [← h]
  rfl

theorem body{j} (i : Input) (h : tag {k} (read 4 i.data) = {tag}) :
    Runs rt i ⟨{pc},[{stack}],[]⟩ {fee} (invoice rows refusal refusal i) := by
  {tick(pc+1, stack, 1)}
  refine Runs.next (push{j} i [{stack}]) (by simp) ?_
"""


def body(m, j, k, tail, reverse, fee):
    pc = m.offset
    tag = 76-pc if reverse else pc-28
    start, end = pc+8, pc+8+len(m.fragment)
    mismatch = f"row{j}.id ^^^ read 4 i.data"
    suffix = mismatch + ",env i"
    values = "v" if m.plain else "bad,v"
    bad = "0" if m.plain else "bad"
    price = "by intro h; exact absurd rfl h" if m.plain else "by intro; unfold refusal cost; rw [h]; rfl"
    path = body_head(j,k,tag,pc,STACK,fee) + f"""  {tick(pc+7, mismatch+",y i,x i,env i")}
  {tick(start, "x i,y i,"+suffix)}
  obtain ⟨{values},good,path⟩ := F{j}.inlined.execute (x i) (y i) (xWord i) (yWord i)
    (rt.take {start}) (rt.drop {end}) [] i [{suffix}] (by simp)
  have segment : Path rt i ⟨{start},[x i,y i,{suffix}],[]⟩ {m.fee} ⟨{end},[{values},{suffix}],[]⟩ := path
  refine Runs.segment segment ?_
"""
    stack = f"{bad},v,{suffix}"
    if m.plain:
        end += 1
        path += f"  {tick(end, stack, 2)}\n"
    if pc != 76:
        path += f"  {tick(end+2, f'{tail},'+stack)}\n  {tick(tail, stack, 8)}\n"
    return path + f"""  have target : slot {k} rows (tag {k} (read 4 i.data)) = some row{j} := by rw [h]; rfl
  rw [fused (p := refusal) complete target entry{j}.identified entry{j}.ret good ({price})]
  have refuse : refusal i = {m.success-7} := by unfold refusal cost; rw [h]; rfl
  rw [refuse]
  exact finish i {m.success-38} {bad} v ({mismatch})
"""


def setup():
    return f"""  {tick(2,"68")}
  {tick(3,"i.data.length,68",2)}
  {tick(4,"flag (i.data.length < 68)")}
  {tick(5,"i.value,flag (i.data.length < 68)",2)}
  {tick(6,"env i")}
  {tick(8,"4,env i")}
  {tick(9,"x i,env i")}
  {tick(11,"36,x i,env i")}
  {tick(12,"y i,x i,env i")}
  {tick(13,"0,y i,x i,env i",2)}
  {tick(14,"read 32 i.data,y i,x i,env i")}
  {tick(16,"224,read 32 i.data,y i,x i,env i")}
  {tick(17,"read 32 i.data >>> 224,y i,x i,env i")}"""


def dispatch(rows, route, tail, reverse, *, stack=STACK, setup=setup,
             body=body, finish=finish):
    shift = 'shift' in route
    n = route['shift' if shift else 'multiplier']
    k = f"(.shr {n})" if shift else f"(.mul {n})"
    mix = f"read 4 i.data >>> {n}" if shift else f"({n} * read 4 i.data)%modulus"
    dest = f"76+modulus-tag {k}" if reverse else f"28+tag {k}"
    fee = 65 if shift else 67
    cases, functions = [], []
    for j, m in sorted(enumerate(rows), key=lambda item: item[1].offset, reverse=reverse):
        cases.append(f"""  · rw [h]
    refine Runs.next (g := 8) (t := ⟨{m.offset},[{stack}],[]⟩) rfl (by simp) (body{j} i h)""")
        functions.append(body(m,j,k,tail,reverse,fee))
    return f"""def refusal := cost {k} {' '.join(map(str,route['refusal']))}

theorem complete : ∀ other ∈ rows, slot {k} rows (tag {k} other.id) = some other := by
  intro r mem
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> rfl

{finish(tail)}
{chr(10).join(functions)}
theorem current (i : Input) : Runs rt i {{}} 0 (invoice rows refusal refusal i) := by
{setup()}
  rw [selector]
  {tick(18, 'read 4 i.data,'+stack)}
  {tick(20, f'{n},read 4 i.data,'+stack)}
  {tick(21, mix+','+stack,3 if shift else 5)}
  {tick(23, f'48,{mix},'+stack)}
  {tick(24, f'tag {k} (read 4 i.data),'+stack)}
  {tick(26, f'{76 if reverse else 28},tag {k} (read 4 i.data),'+stack)}
  {tick(27, f'({dest} (read 4 i.data))%modulus,'+stack)}
  rcases slots {k} (read 4 i.data) with h|h|h|h
{chr(10).join(cases)}
"""
