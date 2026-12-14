"""Untrusted straight-line trace producer for binary uint256 expressions.

Read *emitted bytes*. All PC, immediate, stack, memory, gas and branch guesses
in the generated terms must reduce in Lean. A new optimizer can change these
guesses without changing the statement of Proof.Binary.
"""
import argparse
from pathlib import Path

CASES = {
    'Add': ('0x771602f7', 'addition (xWord i) (yWord i)'),
    'Sub': ('0xb67d77c5', 'subtraction (xWord i) (yWord i)'),
    'Mul': ('0xc8a4ac9c', 'multiplication (x := x i) (yWord i)'),
    'Div': ('0xa391c15b', 'division (y := y i) (xWord i)'),
}


def advance(pc, stack, gas, mem='[]', proof='rfl'):
    return (f'rw [advance (fr := ⟨{pc},[{",".join(stack)}],{mem}⟩) (g := {gas}) '
            f'(by {proof}) (by simp)]')


def rejection(pc, stack):
    return '\n    '.join([advance(pc + 1, stack, 1),
                          advance(pc + 2, ['0'] + stack, 2),
                          advance(pc + 3, ['0', '0'] + stack, 2),
                          'rw [halt (g := 0) (r := true) (data := []) (by rfl)]'])


def prefix(code):
    pc = paid = 0
    stack, lines = [], []
    while code[pc] != 0x57:
        op = code[pc]
        pc += 1
        gas = {2: 5, 4: 5, 6: 5, 0x34: 2, 0x36: 2, 0x5f: 2}.get(op, 3)
        if 0x5f <= op <= 0x7f:
            n = op - 0x5f
            word = int.from_bytes(code[pc:pc+n], 'big')
            if code[pc+n] == 0x18:
                immediate = f'(read {n} (rt.drop {pc}))'
                stack.insert(0, immediate)
            else:
                stack.insert(0, str(word))
            pc += n
        elif 0x80 <= op <= 0x8f:
            stack.insert(0, stack[op - 0x80])
        elif 0x90 <= op <= 0x9f:
            n = op - 0x8f
            stack[0], stack[n] = stack[n], stack[0]
        elif op == 0x35:
            stack[0] = {'4': 'x i', '36': 'y i', '0': '(read 32 (i.data.drop 0))'}[stack[0]]
        elif op == 0x34:
            stack.insert(0, 'i.value')
        elif op == 0x36:
            stack.insert(0, 'i.data.length')
        elif op == 0x15:
            stack[0] = f'(flag ({stack[0]} = 0))'
        else:
            a, b = stack.pop(0), stack.pop(0)
            r = {1: f'(({a}+{b})%modulus)', 2: f'(({a}*{b})%modulus)',
                 3: f'(({a}+modulus-{b})%modulus)', 4: f'({a}/{b})',
                 6: f'(if {b} = 0 then 0 else {a}%{b})', 16: f'(flag ({a} < {b}))', 17: f'(flag ({a} > {b}))',
                 22: f'({a} &&& {b})', 23: f'({a} ||| {b})', 24: f'({a} ^^^ {b})', 28: f'({b} >>> {a})'}[op]
            stack.insert(0, r)
        paid += gas
        lines.append(advance(pc, stack, gas))
    return pc, paid, stack, lines, immediate


def generate(name):
    sig, lemma = CASES[name]
    key = name.lower()
    rt, init = (bytes.fromhex(Path(f'.work/{key}.{part}.hex').read_text())
                for part in ('runtime', 'creation'))
    return render(name, key, sig, lemma, rt, init)


def boot_fee(n):
    words = (n+31)//32
    return 31+6*words+words*words//512


def prices(rt, init):
    intrinsic = 53000 + 2*((len(init)+31)//32) + sum(4 if b == 0 else 16 for b in init)
    frame = boot_fee(len(rt))
    return intrinsic, frame, intrinsic + frame + 200*len(rt)


def boot_proof(n):
    """Prove the short IR.initcode path from both payable and nonpayable entries."""
    creation = boot_fee(n)
    copy = creation-28
    return f"""theorem creation (i : Input) (gas : Nat) :
    run init i gas = (boot rt {creation} i).settle gas := by
  apply verified (n := 10)
  {advance(1, ['i.value'], 2)}
  {advance(3, ['13','i.value'], 3)}
  have edge : step init i ⟨3,[13,i.value],[]⟩ =
      if i.value = 0 then .next 10 ⟨4,[],[]⟩ else .next 10 ⟨13,[],[]⟩ := by rfl
  unfold boot
  split
  next h =>
    rw [ite_eq_left h] at edge
    rw [advance edge (by simp)]
    {advance(6, [str(n)], 3)}
    {advance(7, [str(n)] * 2, 3)}
    {advance(9, ['17',str(n),str(n)], 3)}
    {advance(10, ['0','17',str(n),str(n)], 2)}
    {advance(11, [str(n)], copy, 'rt')}
    {advance(12, ['0',str(n)], 2, 'rt')}
    rw [halt (g := 0) (r := false) (data := rt) (by rfl)]
  next h =>
    rw [ite_eq_right h] at edge
    rw [advance edge (by simp)]
    {rejection(13, [])}"""


def render(name, key, sig, lemma, rt, init, *, source=None, plain=False):
    pc, paid, stack, lines, imm = prefix(rt)
    dest = int(stack[0])
    yes, no = paid + 23, paid + 15
    spare = [f'w{i}' for i in range(len(stack) - 3)]
    args = ' '.join(['c', 'v'] + spare)
    def frame(*xs):
        return '[' + ','.join(list(xs) + spare) + ']'
    n = len(rt)
    creation = boot_fee(n)
    normalize = "\n  simp only [gate, Nat.or_zero]" if plain else ""
    simplify = "\n  try simp only [Nat.zero_or, Nat.or_zero] at exactOp" if "Guarded." in lemma else ""
    imports = "import FormalEVM.Examples.Binary\nimport FormalEVM.IR"
    compiler = "IR.compile"
    if source is not None:
        imports = ("import FormalEVM.IR.Formula\nimport FormalEVM.Proof.Guarded\n"
                   "import FormalEVM.Proof.Average\n"
                   "import FormalEVM.DSL.BinarySource\n\n" + source)
        compiler = "IR.Formula.compile"
    text = f'''-- Generated by scripts/prove.py. Each step is checked by reduction.
import FormalEVM.Proof.Binary
{imports}

namespace FormalEVM.Certificates.{name}
open EVM Proof
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def rt : Bytes := {list(rt)}
def init : Bytes := {list(init)}
def method := Examples.{name}.methods[0]'(by decide +kernel)

theorem emitted : {compiler} Examples.{name} {sig} = some ⟨init,rt⟩ := by decide +kernel

theorem path (i : Input) (n : Nat) :
    replay rt i (n+{len(lines)}) 0 {{}} =
      replay rt i n {paid} ⟨{pc},[{','.join(stack)}],[]⟩ := by
  {chr(10).join('  ' + l for l in lines).strip()}
  all_goals rfl

theorem branch (i : Input) ({args} : Nat) :
    replay rt i 6 {paid} ⟨{pc},{frame(str(dest),'c','v')},[]⟩ =
      some (if c = 0 then ⟨{yes},false,write 32 v⟩ else ⟨{no},true,[]⟩) := by
  have edge : step rt i ⟨{pc},{frame(str(dest),'c','v')},[]⟩ =
      if c = 0 then .next 10 ⟨{pc+1},{frame('v')},[]⟩ else .next 10 ⟨{dest},{frame('v')},[]⟩ := by rfl
  split
  next h =>
    rw [ite_eq_left h] at edge
    rw [advance edge (by simp)]
    {advance(pc+2, ['0','v'] + spare, 2)}
    rw [advance (fr := ⟨{pc+3},{frame()},put [] 0 (write 32 v)⟩) (g := 6) (by
      change Action.next (3+expand [] 0 32) ⟨{pc+3},{frame()},put [] 0 (write 32 v)⟩ = _
      rw [show 3+expand [] 0 32 = 6 by decide +kernel]) (by simp)]
    rw [show put [] 0 (write 32 v) = write 32 v from by simp [put,slice]]
    {advance(pc+5, ['32'] + spare, 3, 'write 32 v')}
    {advance(pc+6, ['0','32'] + spare, 2, 'write 32 v')}
    rw [halt (g := 0) (r := false) (data := write 32 v) (by
      change Action.halt (expand (write 32 v) 0 32) false (slice (write 32 v) 0 32) = _
      simp [slice,expand, List.take_of_length_le])]
  next h =>
    rw [ite_eq_right h] at edge
    rw [advance edge (by simp)]
    {rejection(dest, ['v'] + spare)}

theorem runtime (i : Input) (gas : Nat) :
    run rt i gas = (quote {sig} method {yes} {no} i).settle gas := by
  apply verified (n := {len(lines)+6})
  rw [path i 6, branch, show {imm} = {sig} by decide +kernel]
  have exactOp : Correct method.result (x i) (y i) _ _ := {lemma}{simplify}
  rw [check (m := method) rfl exactOp]{normalize}
  all_goals rfl

{boot_proof(n)}

theorem certified : Binary Examples.{name} "{key}" {sig} init rt {creation} {yes} {no} method where
  valid := Examples.{name}.checked
  unique := rfl
  canonical := by decide +kernel
  selectorID := by decide +kernel
  inputs := rfl
  returns := rfl
  pureMethod := rfl
  deploy := creation
  call := runtime
  initSpec := Proof.initSpec Examples.{name}.checked rfl rfl rfl
  spec := Proof.spec (m := method) (name := "{key}") Examples.{name}.checked rfl rfl rfl rfl rfl
    (by intros; rfl)

end FormalEVM.Certificates.{name}
'''
    return text


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    options = parser.parse_args()
    for name in CASES:
        path = Path(f'FormalEVM/Certificates/{name}.lean')
        proof = generate(name)
        if options.check:
            if path.read_text() != proof:
                raise SystemExit(f'stale proof in {path}')
        else:
            path.write_text(proof)

