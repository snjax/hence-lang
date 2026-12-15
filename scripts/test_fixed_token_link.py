"""Replay a Fixed client against a pinned ERC20 and reject mismatched artifacts."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_token_link as token
import fixed_views as views


def run(folder):
    base = views.fixed.ROOT / "examples/fixed"
    client = base / "Collection.lean"
    package = folder / client.stem
    files = views.run("build", client, package, "native")
    out = folder / "Linked.lean"
    token.link(client, package, out, trust="native")
    expected = out.read_text().split("theorem uses", 1)[0]
    for clause in ("Timed.TotalWithCatalog", "TokenPeer.Installed", "Token.Implements",
                   "TokenPeer.Effects", "Remote.Local.Serves"):
        assert clause in expected, clause
    report = json.loads(out.with_suffix(".lean.trust.json").read_text())
    assert report["policy"] == "native"
    assert {x["name"].split(".")[1] for x in report["additional"]} == {"Client", "TokenLink"}
    item = client.read_text(), client.stem, files
    init = token.literal(token.DEFAULT / "token.creation.hex")
    code = token.literal(token.DEFAULT / "token.runtime.hex")

    def reject(label, data, boot, image, reason):
        try:
            token.replay(data, boot, image, "native")
        except SystemExit as exc:
            if "Certificate.lean:" not in str(exc) or reason not in str(exc):
                raise
        else:
            raise AssertionError(f"accepted {label}")
        print(f"Lean rejected {label}")

    reject("changed runtime", item, init, [*code[:-1], code[-1] ^ 1], "type mismatch")
    reject("changed creation", item, [init[0] ^ 1, *init[1:]], code, "type mismatch")
    other = base / "CountCache.lean"
    files = views.run("build", other, folder / other.stem, "native")
    reject("count() on the ERC20", (other.read_text(), other.stem, files), init, code, "false")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        run(Path(tmp))
