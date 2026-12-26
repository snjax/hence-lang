"""What the loops of one method keep, as `cuts` and `loops` of hints.json. Used by `hence import --prove`.

    python3 scripts/core_rounds.py WORK < METHOD        METHOD is its entry in the specification, as JSON

This runs in the Python with the solvers. Lean proves every word of the answer, so a wrong guess only leaves a condition open."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from backend.lift import files, loops


def main(work):
    method = json.load(sys.stdin)
    name, build = method["signature"], json.loads((work/"build.json").read_text())
    if build.get("methods"):
        build["methods"] = {n: x for n, x in build["methods"].items() if n == name}
    _, trees = files.lift(files.image(work/"runtime.hex"), build)
    if name not in trees:
        sys.exit("the lifter does not follow it")
    cuts, laws, missing = loops.annotate({name: trees[name]}, {"methods": [method]})
    json.dump({"cuts": cuts, "loops": laws, "missing": [[pc, why] for _, pc, why in missing]}, sys.stdout)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
