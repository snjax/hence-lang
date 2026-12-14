"""Check initialization, internal transitions, the public ABI and implicit debit."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TOKEN = (ROOT / "FixedToken.lean").read_text()
EQUATIONS = (ROOT / "token/Equations.lean").read_text()


def compile_lean(directory, name, source, error=None):
    path = directory / f"{name}.lean"
    path.write_text(source)
    result = subprocess.run(["lean", "-j2", "-s", "65536", str(path)], cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, timeout=180)
    if (result.returncode != int(error is not None) or
            (error and error not in result.stdout) or
            any(x in result.stdout for x in ("timeout", "deep recursion", "heartbeat", "sorryAx"))):
        raise AssertionError(name + "\n" + result.stdout[:1800])
    print("Lean", "rejected" if error else "proved", name, flush=True)


def replace(source, before, after):
    assert source.count(before) == 1
    return source.replace(before, after)


def with_equations(source):
    # Use the exact production theorem under a fresh namespace. The imported
    # storage lemmas still refer to the original normalized ledger.
    body = source[source.index("contract FixedToken"):]
    start = EQUATIONS.index("namespace Fixed.Certificate")
    end = EQUATIONS.index("#print axioms implied_debit")
    proofs = EQUATIONS[start:end] + "end Fixed.Certificate\n"
    return ("import token.Invariants\nopen scoped Protocol.Syntax\n" +
            (body + "\n" + proofs).replace("FixedToken", "Variant"))


def check_initialization(directory):
    begin = TOKEN.index("  constructor()")
    end = TOKEN.index("  external view")
    empty = TOKEN[:begin] + TOKEN[end:]
    tests = """
open FixedToken Protocol
example (s : Nat) (u : List Nat) (b : Key → Nat) :
    FixedToken.initializes s u b ↔ b = zeroState := by
  change (⟨{}, .unit⟩ : Answer Key).initializes (invariantHolds u) b ↔ _
  rw [empty_initialization]
  have z : (u.map fun _ => (0 : Nat)).sum = 0 := by induction u <;> simp_all
  simp [invariantHolds, zeroState, supply, z]
"""
    compile_lean(directory, "NoConstructor", replace(empty, "10^24", "0") + tests)
    # No implicit mint to repair a violated invariant.
    compile_lean(directory, "ImpossibleSupply", empty + """
open FixedToken Protocol
example (s : Nat) (u : List Nat) (b : Key → Nat) : ¬ FixedToken.initializes s u b := by
  change ¬ (⟨{}, .unit⟩ : Answer Key).initializes (invariantHolds u) b
  rw [empty_initialization]
  have z : (u.map fun _ => (0 : Nat)).sum = 0 := by induction u <;> simp_all
  simp [invariantHolds, zeroState, supply, z]
""")
    partial = replace(TOKEN, "balance: Nat }", "balance: Nat nonce: Nat }")
    partial = replace(partial, "creator.balance = supply",
                      "creator.balance = supply\n    creator.balance += creator.nonce + limit(creator, creator)")
    compile_lean(directory, "UnspecifiedKeys", partial + """
open FixedToken Protocol
theorem initChanges (s : Nat) :
    (FixedToken.creation s).changes =
      [.assign (.balance ⟨s⟩) supply, .credit (.balance ⟨s⟩) 0] := by rfl
example (s : Nat) (u : List Nat) (b : Key → Nat) (h : FixedToken.initializes s u b)
    (x y : Account) : b (.nonce x) = 0 ∧ b (.limit x y) = 0 := by
  constructor <;> apply Answer.initializes.default_zero h <;>
    simp [initChanges, Change.target]
""")


def check_transitions(directory):
    # Exercise a valued transition in a variant, independently of ERC-20 semantics.
    reset = """
  transition reset(owner: Account, spender: Account): Nat {
    let amount = limit(owner, spender)
    require amount >= 1 else ERC20InsufficientAllowance(spender, amount, 1)
    limit(owner, spender) = 0
    emit Approval(owner, spender, 0)
    return amount
  }

"""
    variant = replace(TOKEN, "  external transfer(", reset + "  external transfer(")
    variant = replace(variant, "    move(src, to, value)",
                      "    let released = reset(src, to)\n"
                      "    require released >= value else ERC20InsufficientAllowance(to, released, value)\n"
                      "    move(src, to, value + released * 2)")
    compile_lean(directory, "TransitionResult", variant + """
open FixedToken Protocol
example (ctx : Context Key) (to : Account) (n : Nat) :
    (FixedToken.transfer ctx to n).changes =
      [.assign (.limit ⟨ctx.sender⟩ to) 0, .unknown (.balance ⟨ctx.sender⟩),
       .credit (.balance to) (n + ctx.read (.limit ⟨ctx.sender⟩ to) * 2)] := by rfl
example (ctx : Context Key) (to : Account) (n : Nat) :
    ((FixedToken.transfer ctx to n).logs.map (·.args)) =
      [[ctx.sender, to.owner, 0], [ctx.sender, to.owner, n + ctx.read (.limit ⟨ctx.sender⟩ to) * 2]] := by rfl
example : (FixedToken.transfer ⟨zeroState, 1, false⟩ ⟨2⟩ 7).fault =
    some (.error ⟨ABI.Token.ERC20InsufficientAllowance, [2, 0, 1]⟩) := by rfl
example : (FixedToken.transfer ⟨fun _ => 4, 1, false⟩ ⟨2⟩ 7).fault =
    some (.error ⟨ABI.Token.ERC20InsufficientAllowance, [2, 4, 7]⟩) := by rfl
""")
    compile_lean(directory, "AssignTransition",
                 replace(variant, "limit(owner, spender) = value", "reset(owner, spender) = value"),
                 "a transition is not assignable")
    view = "  external view allowance(owner: Account, spender: Account) = limit(owner, spender)"
    compile_lean(directory, "TransitionInView",
                 replace(replace(variant, view, ""), reset,
                         reset + view.replace("limit(", "reset(") + "\n"),
                 "bind the transition result with let")
    compile_lean(directory, "BindVoidTransition",
                 replace(TOKEN, "move(src, to, value)", "let spent = move(src, to, value)"),
                 "this transition has no return value")


def check(directory):
    check_initialization(directory)
    check_transitions(directory)
    compile_lean(directory, "MissingView",
                 replace(TOKEN, '  external view symbol() = "FMT"', ""),
                 "Protocol.complete ABI.Token.functions endpoints = true\nis false")
    compile_lean(directory, "ExtraSender",
                 replace(TOKEN, "external transfer(to:", "external transfer(sender: Account, to:"),
                 "ABI.Token.transfer.signature = Protocol.signature")
    compile_lean(directory, "WrongEventType",
                 replace(TOKEN, "emit Transfer(src, dst, value)", "emit Transfer(src, value, dst)"),
                 "ABI.Token.Transfer.signature =")
    compile_lean(directory, "ExternalAsTransition",
                 replace(TOKEN, "move(src, to, value)", "approve(to, value)"),
                 "only internal transitions")
    # Changing the sender leaves the ABI well typed. Check the semantic binding.
    caller = """
example (ctx : Protocol.Context FixedToken.Key) (to : FixedToken.Account) (n : Nat) :
    (FixedToken.transfer ctx to n).changes =
    (FixedToken.move ctx ⟨ctx.sender⟩ to n).changes := by rfl
"""
    compile_lean(directory, "WrongSender",
                 replace(TOKEN, "let src = Account(msg.sender)", "let src = to") + caller,
                 "Tactic `rfl` failed")
    plain = "\n".join(line for line in TOKEN.splitlines()
                      if "let available" not in line and "require available" not in line)
    self_transfer = """
open Protocol Fixed.Certificate
example (ctx : Context Variant.Key) (b : Fixed.Book) (s n : Nat) :
    Equations (Variant.move ctx ⟨s⟩ ⟨s⟩ n).changes (read b) (read b) ↔ n ≤ Fixed.bal b s := by
  change Equations (movementRules s s n) (read b) (read b) ↔ _
  rw [move_equations, solve (u := [s]) (by simp) (by simp) (by simp) rfl]
  simp [Flow,Unspent]
"""
    compile_lean(directory, "DebitWithoutRequire", with_equations(plain) + self_transfer)
    compile_lean(directory, "LostCredit", with_equations(
        replace(TOKEN, "dst.balance += value", "dst.balance += 0")), "Application type mismatch")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / ".work") as scratch:
        check(Path(scratch))
