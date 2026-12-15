"""Check typed Market PC relocation against the checked runtime and proof modules."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import lake_build
from market_pc import IMPORT, MARKET, candidates, layout, references, relocate, rewrite

MODULES = ("Query", "QueryReturn", "QuoteBody", "QuoteFinish", "Direct.Lock")

# Expected references are marked explicitly so the assertion checks *every*
# other byte, including comments, gas, ABI words and literal stack data.
SAMPLE = """import FormalEVM.Market.Code
import FormalEVM.Market.Guards

namespace FormalEVM.Market.Sample
open World.Execution
-- ⟨1203,[571],[]⟩ and f.pc = 1203
def text := "code[1214]? and 63 ∈ EVM.jumpdests code"
def fee : Nat := 997 * 1203 / 1000
def gas : Nat := 571 + 63
def words := [1203,571]
def read (m : EVM.Bytes) := m[1214]?
def data (xs : List Nat) := xs
def value := data [1203,571]
structure Item where
  pc : Nat
  stack : List Nat
  gas : Nat
def item : Item := ⟨1203,[571],63⟩
def same (x : Item) := x.pc = 1203 ∧ x.stack = [571]
def frame : EVM.Frame := ⟨@query,[1203,!reply],[]⟩
def step := EVM.Frame.mk @step [571,1203] []
def payload : EVM.Frame := ⟨@payload,[],[]⟩
def aliased : EVM.Frame := ⟨@aliased,[],[]⟩
def check (x : EVM.Frame) := x.pc = @query ∧ @query = x.pc ∧ x.stack = [!reply]
def opcode := code[@identity]?
def jump := @reject ∈ EVM.jumpdests code
def site := StaticRead.WordGuard code @getGas @reject
def back (p : Process) := Gate.back p @query [571,!reply] 1203
def cont (p : Process) (cost : Nat) (xs : List Nat) := (p.cpu,cost,xs)
def returned (p : Process) := cont p 571 [571,!reply]
def named (p : Process) := cont p 571 (xs := [!reply])

end FormalEVM.Market.Sample
"""


def sample(labels, *, migrate=False, returns=False):
    s = SAMPLE.replace("@payload", str(labels["query"] + 2))
    s = s.replace("@aliased", str(labels["balanceOf"]))
    for name in ("query", "identity", "getGas", "reject"):
        s = s.replace("@" + name, "Layout." + name if migrate else str(labels[name]))
    s = s.replace("@step", "(Layout.query + 6)" if migrate else str(labels["query"] + 6))
    s = s.replace("!reply", "Layout.reply" if returns else str(labels["reply"]))
    return (IMPORT if migrate else b"") + s.encode()


def check_layout(tmp):
    (tmp / "backend").mkdir()
    lean = tmp / "FormalEVM/Market"
    lean.mkdir(parents=True)
    (tmp / "backend/market.json").write_text(json.dumps({"site": 0}))
    (tmp / "backend/market.runtime.hex").write_text("5b00")
    (lean / "Code.lean").write_text("def code : EVM.Bytes := [91,0]")
    (lean / "Layout.lean").write_text("def «site» : Nat := 1")
    try:
        layout(tmp)
    except ValueError as exc:
        assert "Layout.lean" in str(exc)
    else:
        raise AssertionError("accepted stale labels")
    (lean / "Layout.lean").write_text("def «site» : Nat := 0")
    assert layout(tmp) == ({"site": 0}, bytes.fromhex("5b00"))


def check_repair(f, env, labels, code):
    # The old literal is definitionally equal but `rw` needs the same syntax.
    source = f"""import FormalEVM.Market.Layout
import FormalEVM.EVM.Machine

namespace FormalEVM.Market.Sites
example (p : EVM.Frame) (h : p = ⟨{labels['query']},[],[]⟩) :
    p.pc = Layout.query := by rw [h]
end FormalEVM.Market.Sites
""".encode()
    refs = references(labels, code, only=["query"])
    assert ("pc", labels["identity"]) not in refs
    assert ("pc", labels["query"] + 6) not in refs
    f.write_bytes(source)
    try:
        candidates(f, env)
    except ValueError as exc:
        assert "unsolved goals" in str(exc)
    else:
        raise AssertionError("regression requires a failing consumer")
    assert relocate(f, source, refs, env, repair=True) == source.replace(
        str(labels["query"]).encode(), b"Layout.query")
    broken = source.replace(b"p.pc = Layout.query", b"p.pc = Layout.identity")
    f.write_bytes(broken)
    try:
        relocate(f, broken, refs, env, repair=True)
    except ValueError as exc:
        assert "unsolved goals" in str(exc)
    else:
        raise AssertionError("accepted a repair with unsolved goals")


def check_walk(f, env, labels, refs):
    # Restore only the old immediates. Running the actual proof catches
    # accidental rewrites of both the other PUSH2 before SWAP and stack data.
    expected = (MARKET / "Direct/Lock.lean").read_bytes()
    src = expected.replace(b"push2 Layout.query,jump",
                           f"push2 {labels['query']},jump".encode())
    assert src != expected
    f.write_bytes(src)
    assert rewrite(src, candidates(f, env), refs) == expected


def main():
    labels, code = layout()
    plain = references(labels, code)
    opted = references(labels, code, ["reply"])
    for name in ("unknown", "identity", "balanceOf"):
        try:
            references(labels, code, [name])
        except ValueError:
            continue
        raise AssertionError(f"accepted ambiguous or non-jump continuation {name}")
    n = str(labels["query"])
    assert rewrite(n.encode(), [f"pc 0 {n}", f"tail 0 {n}"], opted) == n.encode()
    # Unlabelled JUMPDEST and control flow changes terminate offsets.
    assert set(references({"start": 0}, bytes.fromhex("5b6001565f5b5f"))) == {
        ("pc", 0), ("jump", 0), ("pc", 1), ("pc", 3)}
    lake_build.build(*("FormalEVM.Market." + m for m in MODULES))
    with TemporaryDirectory() as tmp:
        check_layout(Path(tmp))
        f = Path(tmp) / "Sites.lean"
        env = lake_build.lean_environment(lake_build.ROOT)
        source = sample(labels)
        f.write_bytes(source)
        rows = candidates(f, env)
        assert rewrite(source, rows, plain) == sample(labels, migrate=True)
        edited = rewrite(source, rows, opted)
        assert edited == sample(labels, migrate=True, returns=True)
        f.write_bytes(edited)
        assert rewrite(edited, candidates(f, env), opted) == edited
        check_repair(f, env, labels, code)
        check_walk(f, env, labels, plain)
    print("Market PC relocation passed typed, ambiguous, opt-in, repair, walk and idempotence checks")


if __name__ == "__main__":
    main()
