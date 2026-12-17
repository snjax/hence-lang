"""Generate Lean proofs over the bytecode of acyclic ABI dispatchers.

The proposed control-flow graph and gas accounting have no authority.
Lean checks each edge with EVM.step, jump destinations against the entire
runtime and all path predicates against the independent DSL classifier.
"""
from dataclasses import dataclass, field
from textwrap import indent


@dataclass
class Block:
    start: int
    stack: tuple
    steps: list = field(default_factory=list)
    fee: int = 0
    arms: list = field(default_factory=list)
    test: str = ""
    exit: str = ""


def frame(pc, stack):
    return f'⟨{pc},[{",".join(stack)}],[]⟩'


class Tree:
    """Symbolically execute pure prefixes, cutting at the first storage read."""

    def __init__(self, code):
        self.code = code
        self.facts = {}
        self.blocks = []
        self.root = self.scan(0, ())

    def scan(self, pc, initial, depth=0):
        if depth > 16 or len(self.blocks) >= 128:
            raise ValueError("dispatcher too large or cyclic")
        block = Block(pc, initial)
        self.blocks.append(block)
        stack = list(initial)
        pop = lambda: stack.pop(0)
        for _ in range(128):
            if not 0 <= pc < len(self.code) or len(stack) > 64:
                raise ValueError("invalid dispatcher frame")
            op = self.code[pc]
            self.facts[f'op{pc}'] = f'(codeFactory[{pc}]?.getD 0).toNat = {op}'
            next_pc, cost, proof = pc + 1, 3, ""
            if op in (0x54, 0xfd):
                block.exit = "load" if op == 0x54 else "revert"
                block.end, block.out = pc, tuple(stack)
                return block
            if 0x60 <= op <= 0x7f:
                width = op - 0x5f
                next_pc += width
                n = int.from_bytes(self.code[pc+1:next_pc], "big")
                stack.insert(0, str(n))
                self.facts[f'a{pc}'] = f'read {width} (codeFactory.drop ({pc}+1)) = {n}'
                if width in (1,4,20):
                    proof = f'Proof.Steps.push{width} op{pc} a{pc}'
                else:
                    proof = f'by simp only [step, op{pc}]; rw [← a{pc}]; rfl'
            elif op == 0x5f:
                stack.insert(0, '0')
                cost = 2
            elif 0x80 <= op <= 0x8f:
                stack.insert(0, stack[op - 0x80])
            elif 0x90 <= op <= 0x9f:
                n = op - 0x8f
                stack[0], stack[n] = stack[n], stack[0]
            elif op == 0x50:
                pop()
                cost = 2
            elif op == 0x34:
                stack.insert(0, 'i.value')
                cost = 2
            elif op == 0x36:
                stack.insert(0, 'i.data.length')
                cost = 2
            elif op == 0x35:
                stack.insert(0, f'(read 32 (i.data.drop {pop()}))')
            elif op == 0x15:
                stack.insert(0, f'(flag ({pop()} = 0))')
            elif op in (0x10, 0x11, 0x14):
                x, y = pop(), pop()
                symbol = {0x10: '<', 0x11: '>', 0x14: '='}[op]
                stack.insert(0, f'(flag ({x} {symbol} {y}))')
            elif op in (0x16, 0x17, 0x18, 0x1c):
                x, y = pop(), pop()
                symbol = {0x16: '&&&', 0x17: '|||', 0x18: '^^^', 0x1c: '>>>'}[op]
                if op == 0x1c:
                    x, y = y, x
                stack.insert(0, f'({x} {symbol} {y})')
            elif op == 0x5b:
                cost = 1
            elif op == 0x57:
                dest, test = pop(), pop()
                if not dest.isdecimal():
                    raise ValueError("dynamic jump")
                self.facts[f'j{dest}'] = f'{dest} ∈ jumpdests codeFactory'
                block.test = f'{test} = 0'
                block.arms = [self.scan(p, tuple(stack), depth+1) for p in (pc+1, int(dest))]
                next_pc = f'if {block.test} then {pc}+1 else {dest}'
                proof = f'Proof.Steps.conditional op{pc} j{dest}'
                cost = 10
            else:
                raise ValueError(f'unsupported entry opcode {op:#04x} at {pc}')
            proof = proof or f'by simp only [step, op{pc}] <;> rfl'
            target = frame(next_pc, stack)
            block.steps.append(f'refine Path.first (g := {cost}) (b := {target}) ({proof}) (by simp) ?_')
            block.fee += cost
            if block.arms:
                block.end, block.out = next_pc, tuple(stack)
                return block
            pc = next_pc
        raise ValueError("no cut point")


def abstract(predicate):
    """Propose the four sufficient statistics of a single-address ABI."""
    return (predicate.replace('((read 32 (i.data.drop 0)) >>> 224)', 'sig')
            .replace('(read 32 (i.data.drop 4))', 't')
            .replace('i.value', 'v').replace('i.data.length', 'n'))


def read_fee(code, pc):
    """Propose the non-SLOAD fee. ReadWord checks shape and cost separately."""
    if code[pc + 1:pc + 4] == bytes.fromhex('5f5259'):
        return 12
    if code[pc + 1:pc + 5] == bytes.fromhex('5f526020'):
        return 13
    return 25


def factory(code, get, make):
    """Return the exact entry sites and a proof, both checked against the bytes."""
    try:
        tree = Tree(code)
    except IndexError as e:
        raise ValueError("dispatcher stack underflow") from e
    sites = {}
    helpers = []

    def emit(b, prev, paid, conditions):
        k = len(conditions)
        lines = []
        start, stop = frame(b.start, b.stack), frame(b.end, b.out)
        if b.steps:
            lines.append(f'have p{k} : Path codeFactory i {start} {b.fee} {stop} := by')
            lines.extend('  '+step for step in b.steps)
            lines.append('  exact .refl _')
            prev = f'({prev}.trans p{k})' if prev else f'p{k}'
        paid += b.fee
        if b.arms:
            lines.append(f'by_cases h{k} : {b.test}')
            for side, child in enumerate(b.arms):
                branch = 'ite_eq_right' if side else 'ite_eq_left'
                lines.append(f'· rw [{branch} h{k}] at p{k}')
                cond = ('¬ ' if side else '') + f'({abstract(b.test)})'
                body = emit(child, prev, paid, conditions + [cond])
                lines.append(indent(body, '  '))
        else:
            op = f'op{b.end}'
            if b.exit == "revert":
                result = 'none'
                finish = f'exact ⟨_,_,{prev},by simp only [step,{op}] <;> rfl⟩'
            else:
                route = {1:'lookup', 2:'create'}.get(len(b.out))
                if not route or route in sites:
                    raise ValueError("ambiguous storage cut point")
                sites[route] = (b.end, paid)
                result = f'some (.{route} t)'
                finish = f'exact ⟨{prev},{op}⟩'
            lemma = f'classifyLeaf{len(helpers)}'
            hypotheses = '\n    '.join(f'(h{l} : {x})' for l, x in enumerate(conditions))
            rules = ['Nat.or_eq_zero_iff', 'narrow', 'Proof.flag_zero', 'Nat.not_lt']
            if '^^^' in hypotheses:
                rules.append('Proof.xor_zero')
            helpers.append(f"""theorem {lemma} (v n t sig : Nat)
    {hypotheses} :
    choose {get} {make} v n t sig = {result} := by
  simp only [{', '.join(rules)}] at *
  unfold choose
  grind
""")
            args = ' '.join(f'h{l}' for l in range(k))
            lines.append(f'simp only [List.drop_zero, EVM.selector] at {args}' if 'sig' in hypotheses else 'skip')
            lines.append(f'rw [{lemma} _ _ _ _ {args}]')
            lines.append(finish)
        return '\n'.join(lines)

    body = emit(tree.root, '', 0, [])
    if set(sites) != {'lookup', 'create'}:
        raise ValueError("missing factory operation")
    target = ' '.join('⟨%d,%d⟩' % sites[key] for key in ('lookup','create'))
    equations = ' ∧\n    '.join(tree.facts.values())
    proof = f"""open EVM IR.Auto.FactoryEntry

{chr(10).join(helpers)}
theorem entryLayout :
    {equations} := by native_decide

theorem dispatch : Dispatch net.cfg codeFactory {target} := by
  have ok : DSL.AtomicFactory.valid net.cfg = true := by native_decide
  have getId : DSL.AtomicFactory.selector net.cfg.lookupABI = {get} := by native_decide
  have makeId : DSL.AtomicFactory.selector net.cfg.createABI = {make} := by native_decide
  refine ⟨ok, ?_⟩
  intro i
  rw [Matches, classify ok, getId, makeId, token, tag]
  obtain ⟨{','.join(tree.facts)}⟩ := entryLayout
{indent(body, '  ')}
"""
    return sites, proof
