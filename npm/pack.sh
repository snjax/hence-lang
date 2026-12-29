#!/usr/bin/env bash
# Runs when packing the checkout. Installing the resulting tgz needs no scripts.
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C
umask 022
cache=.work/npm-cli
mkdir -p "$cache"
stage=$(mktemp -d "$cache/build.XXXXXX")
trap 'rm -rf "$stage"' EXIT
root="$stage/engine"
mkdir "$root"

fetch() {
    local name=$1 url=$2 expected=$3
    if [[ ! -f $cache/$name ]]; then
        curl --fail --location --silent --show-error --retry 3 "$url" -o "$stage/$name"
        echo "$expected  $stage/$name" | sha256sum --check --status
        mv "$stage/$name" "$cache/$name"
    fi
    echo "$expected  $cache/$name" | sha256sum --check >&2
}

fetch runtime.tar.gz \
    'https://github.com/astral-sh/python-build-standalone/releases/download/20261215/cpython-3.12.16%2B20261215-x86_64-unknown-linux-gnu-install_only_stripped.tar.gz' \
    482ab7e324d42b0701f9ae88a8a86e9591b84a9a89d69e91d760796474609aad
cvc5=cvc5-1.5.0-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.whl
z3=z3_solver-5.5.0.0-py3-none-manylinux_2_27_x86_64.whl
fetch "$cvc5" \
    "https://files.pythonhosted.org/packages/5c/af/9658d3ff22b1092c2d139d535bc3741a731ce4e33090ee341372cd6cef19/$cvc5" \
    ee2f549c6f4e577045a7e5fbec6a1ce6a4f4494c973bbfdcb4d89d869e7eb089
fetch "$z3" \
    "https://files.pythonhosted.org/packages/7e/46/fae38234604627a175c91baa0a02bcb4c42786e33102a0f83cd3604e5965/$z3" \
    fd14a8733748c4e5a6f8aa458ab592753436c97ee0900a17bcfd6f618bc7d060
fetch Z3-LICENSE.txt https://raw.githubusercontent.com/Z3Prover/z3/z3-5.5.0/LICENSE.txt \
    e617cad2ab9347e3129c2b171e87909332174e17961c5c3412d0799469111337

# Keep the runtime relocatable. Ship neither pip nor a second copy of libz3.
# Hence never uses the Berkeley DB module. Its licence has terms that the rest does not have.
# npm/licenses covers the libraries linked into this Python and cvc5. Update it with the pins above.
tar -xzf "$cache/runtime.tar.gz" -C "$root" --exclude='*/site-packages/*' --exclude='*/ensurepip/*' \
    --exclude='*/lib-dynload/_dbm.*' \
    python/bin/python3.12 python/lib/python3.12
if grep -rqa 'Berkeley DB' "$root/python/bin" "$root/python/lib/python3.12/lib-dynload"; then
    echo "The bundled Python still contains Berkeley DB" >&2
    exit 1
fi
site="$root/python/lib/python3.12/site-packages"
mkdir -p "$site"
unzip -qo "$cache/$cvc5" -d "$site"
unzip -qo "$cache/$z3" 'z3/*.py' 'z3/lib/libz3.so' '*.dist-info/*' -d "$site"
cp "$cache/Z3-LICENSE.txt" "$site/"
python="$root/python/bin/python3.12"
"$python" -IB - "$site" <<'PY'
from importlib.metadata import version
from pathlib import Path
import sys
# The upstream loader searches the caller's directory before the wheel.
site = Path(sys.argv[1]).resolve()
loader = site / "z3/z3core.py"
code = loader.read_text()
marker = "_failures = []"
if code.count(marker) != 1:
    raise SystemExit("Review the new Z3 loader")
loader.write_text(code.replace(marker, "_all_dirs = [_z3_lib_resource_path]\n" + marker))
for line in Path("requirements-solvers.txt").read_text().splitlines():
    name, expected = line.split("==")
    if version(name) != expected:
        raise SystemExit(f"Bundled {name} differs from requirements-solvers.txt")
PY

# Package tracked inputs of the engine only: no caches, no proofs, no tests, no Markdown. untrusted/test_archive.py compares.
"$python" -IB - <<'PY' | tar -cf - --null -T - | tar -xf - -C "$root"
from pathlib import Path
import re, subprocess, sys
tracked = subprocess.check_output(["git", "ls-files", "-z", "--", "LICENSE", "npm/licenses", "lean-toolchain", "lakefile.toml",
    "lake-manifest.json", "requirements-solvers.txt", "scripts/hence.py", "scripts/core*", "scripts/solver_server.py",
    "scripts/solver_unknowns.py", "backend/core", "backend/lift", "Hence", "examples/core", "examples/auto", "examples/fixed/Token.hence",
    ":!*.md", ":!scripts/core_lanes.py", ":!scripts/core_corpus.py", ":!scripts/core_prices.py", ":!scripts/core_unproved.py", ":!scripts/core_replay.lean"], text=True).split("\0")[:-1]
# What the engine imports, and nothing else from this folder.
known = {x for x in tracked if x.startswith("Hence/")}
found, todo = set(), [x for x in known if x.startswith(("Hence/Core/", "Hence/Theory.lean"))]
while todo:
    if (x := todo.pop()) not in found:
        found.add(x)
        todo += [y for m in re.findall(r"^(?:public )?import (?:all )?(Hence[\w.]*)", Path(x).read_text(), re.M) if (y := m.replace(".", "/") + ".lean") in known]
sys.stdout.write("\0".join(sorted({x for x in tracked if x not in known} | found)))
PY
# Lean asks this Python about linear conditions, and the engine does not start without both solvers.
"$python" -E -s -B "$root/scripts/core_solvers.py" --probe | grep -qx ready
tar --sort=name --mtime=@0 --owner=0 --group=0 --mode='u+rwX,go+rX,go-w' -C "$root" -cf - . \
    | gzip -n -6 > "$stage/engine.tar.gz"
sha256sum "$stage/engine.tar.gz" | cut -d' ' -f1 > "$stage/engine.sha256"
mv "$stage"/engine.{tar.gz,sha256} npm/
