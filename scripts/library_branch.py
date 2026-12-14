"""Use the two outcomes of JUMPI for an unguarded formula and a computed jump."""
import inline
from library_path import tick, fail, indent
from library_fast import BLOCKS


# External fragments enter with [y, x, selector]. The arithmetic itself
# brings the selector to the top for a full comparison before the return.
# Each checked arm has room for 6 arithmetic instructions and a PUSH4/XOR.
# Instructions before and after the comparison, then the arithmetic lemma.
ARMS = {
    "add": ("81018092", "9111", "Branch.add"),
    "sub": ("80820392", "9110", "Fast.sub"),
    "div": ("8015910491", "", "Fast.div"),
}
RETURN = bytes.fromhex("5f52595ff3")
STACK = "y i,x i,key i"
GATE = "flag (i.value < flag (i.data.length > 67))"


def kind(m):
    return BLOCKS[m.plain, m.fragment][0]


def search(rows):
    if len(rows) != 4 or any((m.plain, m.fragment) not in BLOCKS for m in rows):
        return None
    if any(kind(m) != "average" if m.plain else kind(m) not in ARMS for m in rows):
        return None
    first = [m for m in rows if m.plain]
    if len(first) != 1 or not first[0].selector:
        return None
    slots = {m.selector & 48: m for m in rows if not m.plain}
    if set(slots) == {16, 32, 48}:
        return [first[0], slots[48], slots[32], slots[16]]
    return None


def arm(m):
    before, after, _ = ARMS[kind(m)]
    return bytes.fromhex(before) + bytes([0x63, *m.selector.to_bytes(4, "big"), 0x18]) + bytes.fromhex(after)


def opcode_fee(op):
    # Within these fragments only DIV is outside the verylow tier.
    return 5 if op == 4 else 3


def layout(order):
    first, *rest = order
    # Cancel a malformed selector by multiplying by the predicate
    # CALLVALUE < (CALLDATASIZE > 67). Zero maps to the direct REVERT.
    rt = bytearray.fromhex("5f3560e01c60433611341002600435602435")
    rt.extend([0x82, 0x63, *first.selector.to_bytes(4, "big"), 0x18, 0x83, 0x60, 48,
               0x16, 0x60, 95, 0x03, 0x57])
    first.offset, first.success = len(rt), 75 + first.fee + 12
    rt.extend(first.fragment + RETURN)
    for m in rest:
        m.offset = 95 - (m.selector & 48)
        assert len(rt) == m.offset
        block = arm(m)
        rt.extend([0x5b, *block, 0x60, 99, 0x56])
        rt.extend(bytes(m.offset + 16 - len(rt)))
        paid = sum(opcode_fee(chunk[0]) for chunk in inline.decode(block))
        m.success = 75 + 1 + paid + 3 + 8 + 29
        m.failure = m.success - 7
    assert len(rt) == 95
    rt.extend(bytes.fromhex("5b5f5ffd5b17605f57") + RETURN)
    return bytes(rt), {"shift": 0, "mask": 48, "invalid": 80,
                       "refusal": [80, *(m.failure for m in reversed(rest))]}


def push_id(pc, j, stack):
    return f"""have push (stk : List Nat) :
      step rt i ⟨{pc},stk,[]⟩ = .next 3 ⟨{pc+5},row{j}.id::stk,[]⟩ := by
    have eq : read 4 (rt.drop {pc+1}) = row{j}.id := by decide +kernel
    rw [← eq]
    rfl
  refine Runs.next (push [{stack}]) (by simp) ?_"""


def prove_fragment(pc, data, j):
    """Emit symbolic steps and recover the exact stack used in the postcondition."""
    stack = ["(y i)", "(x i)", "(key i)"]
    lines = []
    for chunk in inline.decode(data):
        op = chunk[0]
        pc += len(chunk)
        if 0x80 <= op <= 0x8f:
            stack.insert(0, stack[op-0x80])
        elif 0x90 <= op <= 0x9f:
            n = op-0x8f
            stack[0], stack[n] = stack[n], stack[0]
        elif op == 0x63:
            lines.append(push_id(pc-5, j, ",".join(stack)))
            stack.insert(0, f"row{j}.id")
            continue
        elif op == 0x60:
            stack.insert(0, str(chunk[1]))
        elif op == 0x15:
            stack[0] = f"(flag ({stack[0]} = 0))"
        else:
            stack.insert(0, inline.binary(op, stack.pop(0), stack.pop(0)))
        lines.append(tick(pc, ",".join(stack), opcode_fee(op)))
    return "\n  ".join(lines), stack, pc


def ret(pc, extra):
    """A return may leave unrelated words on the stack."""
    suffix = "," + extra if extra else ""
    return f"""{tick(pc+1, "0,v"+suffix, 2)}
refine Runs.next (g := 6) (t := ⟨{pc+2},[{extra}],put [] 0 (write 32 v)⟩) (by
  change Action.next (3+expand [] 0 32) ⟨{pc+2},[{extra}],put [] 0 (write 32 v)⟩ = _
  rw [show 3+expand [] 0 32 = 6 by decide +kernel]) (by simp) ?_
rw [show put [] 0 (write 32 v) = write 32 v from by simp [put,slice]]
refine Runs.next (g := 2) (t := ⟨{pc+3},[32{suffix}],write 32 v⟩) (by
  change Action.next 2 ⟨{pc+3},[32*words (write 32 v).length{suffix}],write 32 v⟩ = _
  simp [words]) (by simp) ?_
{tick(pc+4, "0,32"+suffix, 2, 'write 32 v')}
exact Runs.stop (g := 0) (rev := false) (data := write 32 v) (by
  change Action.halt (expand (write 32 v) 0 32) false (slice (write 32 v) 0 32) = _
  simp [slice,expand,List.take_of_length_le])"""


def finish():
    return f"""theorem finish (i : Input) (fee a b v : Nat) :
    Runs rt i ⟨99,[a,b,v],[]⟩ fee
      (if (a ||| b) = 0 then ⟨fee+29,false,write 32 v⟩ else ⟨fee+22,true,[]⟩) := by
  {tick(100, 'a,b,v', 1)}
  {tick(101, 'a ||| b,v')}
  {tick(103, '95,a ||| b,v')}
  have edge : step rt i ⟨103,[95,a ||| b,v],[]⟩ =
      if (a ||| b) = 0 then .next 10 ⟨104,[v],[]⟩ else .next 10 ⟨95,[v],[]⟩ := rfl
  split
  next h =>
    rw [ite_eq_left h] at edge
    refine Runs.next edge (by simp) ?_
    {indent(ret(104,''),4)}
  next h =>
    rw [ite_eq_right h] at edge
    refine Runs.next edge (by simp) ?_
    {indent(fail(95,'v'),4)}

theorem directReturn (i : Input) (v : Nat) :
    Runs rt i ⟨42,[v,key i],[]⟩ 99 ⟨111,false,write 32 v⟩ := by
  {indent(ret(42,'key i'))}
"""


def body(m, j, first):
    tag = m.selector & 48
    lines, stack, pc = prove_fragment(m.offset+1, arm(m), j)
    mismatch = f"(row{j}.id ^^^ (key i))"
    assert mismatch == stack[int(kind(m) != "div")]
    jump = ",".join(stack)
    swap = f"  rw [Nat.or_comm _ {mismatch}]\n" if kind(m) == "div" else ""
    return f"""theorem body{j} (i : Input) (direct : row{first}.id ^^^ key i ≠ 0)
    (h : bucket (key i) = {tag}) :
    Runs rt i ⟨{m.offset},[{STACK}],[]⟩ 75 (invoice rows invalid refusal i) := by
  {tick(m.offset+1, STACK, 1)}
  {lines}
  {tick(pc+2, '99,'+jump)}
  {tick(99, jump, 8)}
  have target : slot (.shr 0) rest (bucket (key i)) = some row{j} := by rw [h]; rfl
  have valid : allowed i := by
    apply Classical.byContradiction
    intro bad
    rw [key_eq,ite_eq_right bad] at h
    contradiction
  have price : refusal i = {m.failure} := by
    rw [key_eq,ite_eq_left valid] at h
    unfold refusal cost
    unfold bucket at h
    rw [h]
    rfl
  have good := {ARMS[kind(m)][2]} F{j}.inlined i
  rw [checkedBill (unknown := refusal) complete direct (by rw [h]; decide) target
    entry{j}.identified entry{j}.ret good price, price]
{swap}  exact finish i {m.success-29} {" ".join(stack)}
"""


def dispatch(rows, route):
    first, *others = sorted(range(4), key=lambda j: rows[j].offset)
    check = f"row{first}.id ^^^ key i"
    tag = "bucket (key i)"
    dest = f"(95 + modulus - {tag})%modulus"
    lines, _, _ = prove_fragment(33, rows[first].fragment, first)
    methods = "\n".join(body(rows[j], j, first) for j in others)
    cases = "\n".join(f"""  · rw [h]
    exact Runs.next (g := 10) (t := ⟨{rows[j].offset},[{STACK}],[]⟩) (edge i {rows[j].offset} _ _ (by decide +kernel) direct)
      (by simp) (body{j} i direct h)""" for j in reversed(others))
    return f"""open Proof.LibraryABI.Branch
def invalid (_ : Input) := {route['invalid']}
def refusal := cost (.shr 0) {' '.join(map(str,route['refusal']))}
def rest := [{','.join(f'row{j}' for j in others)}]

theorem complete : ∀ r ∈ rows, choose row{first} rest r.id = some r := by
  intro r mem
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> rfl

{finish()}
theorem directBody (i : Input) (hit : {check} = 0) :
    Runs rt i ⟨33,[{STACK}],[]⟩ 75 (invoice rows invalid refusal i) := by
  {lines}
  rw [firstBill (by decide) hit entry{first}.identified entry{first}.ret (Fast.average F{first}.inlined i)]
  exact directReturn i _

{methods}
theorem reject (i : Input) (direct : {check} ≠ 0) (h : {tag} = 0) :
    Runs rt i ⟨95,[{STACK}],[]⟩ 75 (invoice rows invalid refusal i) := by
  have price : allowed i → invalid i = refusal i := by
    intro ok
    rw [key_eq,ite_eq_left ok] at h
    unfold bucket at h
    unfold refusal cost
    rw [h]
    rfl
  rw [miss complete direct rfl h price]
  {indent(fail(95,STACK))}

theorem edge (i : Input) (n reason : Nat) (stk : List Nat)
    (dest : n ∈ jumpdests rt) (nz : reason ≠ 0) :
    step rt i ⟨32,n::reason::stk,[]⟩ = .next 10 ⟨n,stk,[]⟩ := by
  change (if reason = 0 then Action.next 10 ⟨33,stk,[]⟩
      else if n ∈ jumpdests rt then .next 10 ⟨n,stk,[]⟩ else .exception) = _
  rw [ite_eq_right nz,ite_eq_left dest]

theorem current (i : Input) : Runs rt i {{}} 0 (invoice rows invalid refusal i) := by
  {tick(1,'0',2)}
  {tick(2,'read 32 i.data')}
  {tick(4,'224,read 32 i.data')}
  {tick(5,'read 32 i.data >>> 224')}
  rw [selector]
  {tick(7,'67,read 4 i.data')}
  {tick(8,'i.data.length,67,read 4 i.data',2)}
  {tick(9,'flag (i.data.length > 67),read 4 i.data')}
  {tick(10,'i.value,flag (i.data.length > 67),read 4 i.data',2)}
  {tick(11,GATE+',read 4 i.data')}
  {tick(12,'key i',5)}
  {tick(14,'4,key i')}
  {tick(15,'x i,key i')}
  {tick(17,'36,x i,key i')}
  {tick(18,STACK)}
  {tick(19,"key i,"+STACK)}
  {push_id(19,first,"key i,"+STACK)}
  {tick(25,check+","+STACK)}
  {tick(26,"key i,"+check+","+STACK)}
  {tick(28,"48,key i,"+check+","+STACK)}
  {tick(29,"48 &&& key i,"+check+","+STACK)}
  rw [show 48 &&& key i = bucket (key i) by simp [bucket,tag,Index.mix]]
  {tick(31,"95,"+tag+","+check+","+STACK)}
  {tick(32,dest+","+check+","+STACK)}
  by_cases direct : {check} = 0
  · rw [direct]
    exact Runs.next (g := 10) (t := ⟨33,[{STACK}],[]⟩) rfl (by simp) (directBody i direct)
  have tags : {tag} = 0 ∨ {tag} = 16 ∨ {tag} = 32 ∨ {tag} = 48 := slots (.shr 0) (key i)
  rcases tags with h|h|h|h
  · rw [h]
    exact Runs.next (g := 10) (t := ⟨95,[{STACK}],[]⟩) (edge i 95 _ _ (by decide +kernel) direct) (by simp) (reject i direct h)
{cases}
"""
