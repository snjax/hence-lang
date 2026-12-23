#!/usr/bin/env python3
"""Sources of the older engines in Core. scripts/core_migrate.py has to convert
or refuse every source that Core does not read, the files in
examples/core/migrated have to be its results, and the formulas in them have to
give what the old text says: exact numbers, no value for a negative difference
or a zero divisor, and a result below 2^256.
Usage: test_migrate.py [INPUTS] [SEED]"""
import ast, json, random, re, subprocess, sys, tempfile
from pathlib import Path
from simulate import ROOT, Revert, World, load

OUT = "examples/core/migrated"


def run(*args):
    return subprocess.run(args, cwd=ROOT, capture_output=True, text=True)


def meaning(expression, env):
    """The value of an old formula, or None."""
    def go(e):
        match e:
            case ast.Expression(body):
                return go(body)
            case ast.Constant(n):
                return n
            case ast.Name(x):
                return go(env[x]) if isinstance(env[x], ast.AST) else env[x]
            case ast.BinOp(x, op, y):
                x, y = go(x), go(y)
                if x is None or y is None:
                    return None
                match op:
                    case ast.Add(): return x + y
                    case ast.Sub(): return x - y if y <= x else None
                    case ast.Mult(): return x * y
                    case ast.Div(): return x // y if y else None
                    case ast.BitXor(): return x**y
        raise ValueError(ast.dump(e))
    n = go(ast.parse(expression, mode="eval"))
    return n if n is not None and n < 2**256 else None


def formulas(old, new, count, rng):
    text, spec = (ROOT / old).read_text(), load(new)
    # `^` binds weaker than `+` in Python. The constants here are single powers.
    env = {x: ast.parse(v, mode="eval").body for x, v in re.findall(r"^\s*const (\w+) = (.*)", text, re.M)}
    names = [m["name"] for m in spec["methods"]]
    seen = {True: 0, False: 0}
    rows = re.findall(r"external pure (\w+)\((.*?)\) =\s*(.*)", text)
    assert [name for name, *_ in rows] == names, old
    for name, params, expression in rows:
        inputs = [p.split(":")[0].strip() for p in params.split(",")]
        for _ in range(count):
            args = [rng.choice([0, 1, 2, 999, rng.randrange(10**6), rng.randrange(2**128), rng.randrange(2**256),
                                2**255, 2**256 - 1]) for _ in inputs]
            w = World()
            at = w.deploy(spec, 1)
            try:
                got = w.call(1, at, name, *args)
            except Revert:
                got = None
            expected = meaning(expression, env | dict(zip(inputs, args)))
            assert got == expected, f"{old}: {name}{tuple(args)} is {got}, expected {expected}"
            seen[got is not None] += 1
    return seen


def plain(spec):
    """A specification without its lines, the names of its inputs and the order of its methods."""
    methods = [m | {"inputs": [s | {"name": ""} for s in m["inputs"]]} for m in spec["methods"]]
    rest = {k: v for k, v in spec.items() if k not in ("file", "methods")}
    return re.sub(r'"line": \d+', '"line": 0', json.dumps([rest, sorted(methods, key=lambda m: m["signature"])]))


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    files = run("git", "ls-files", "*.hence").stdout.split()
    files = [f for f in files if not f.startswith(("examples/core/", "tests/core/"))]
    spec = "lake env lean --run scripts/core_spec.lean --check".split()
    unread = [r.split(":")[0][4:] for r in run(*spec, *files).stdout.splitlines() if r.startswith("no")]
    migrate = run(sys.executable, "scripts/core_migrate.py", "--check", OUT, *unread)
    rows = migrate.stdout.splitlines()
    assert migrate.returncode == 0, migrate.stdout + migrate.stderr
    done = [r[4:] for r in rows if r.startswith("ok")]
    assert len(rows) == len(unread)
    made = {f"{OUT}/{f.removeprefix('examples/')}": f for f in done}
    there = {str(p.relative_to(ROOT)) for p in (ROOT / OUT).rglob("*.hence")}
    assert set(made) == there, set(made) ^ there
    bad = [r for r in run(*spec, *made).stdout.splitlines() if not r.startswith("ok")]
    assert not bad, bad
    print(f"{len(files)} sources, {len(files) - len(unread)} read as they are, {len(done)} converted, {len(unread) - len(done)} refused")

    tested, seen = 0, {True: 0, False: 0}
    for new, old in made.items():
        if "external pure" in (ROOT / old).read_text():
            tested += 1
            for k, n in formulas(old, new, count, rng).items():
                seen[k] += n
    assert min(seen.values()) > 0
    print(f"{tested} files with formulas agree with the old text: {seen[True]} values, {seen[False]} calls without a value")

    # The library token with the texts of OpenToken is OpenToken.
    text = (ROOT / OUT / "tokens/OpenTwo.hence").read_text().replace("../../tokens/", "")
    with tempfile.TemporaryDirectory() as tmp:
        for library in (ROOT / "examples/core/tokens").glob("*.hence"):
            (Path(tmp) / library.name).write_text(library.read_text())
        file = Path(tmp) / "OpenTwo.hence"
        file.write_text(text.replace("Open Two", "Open Token").replace("OP2", "OPN"))
        short = load(str(file))
    assert plain(short) == plain(load(f"{OUT}/tokens/OpenToken.hence"))
    print("the library token and the whole token are the same specification")


if __name__ == "__main__":
    main()
