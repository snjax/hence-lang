"""Exercise heterogeneous address roles with independently generated ABI and proof inputs."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import account_package
import fixed_roles as roles
import fixed_views as views
from test_fixed_accounts_link import provider
from test_market import rejected

ROOT = views.fixed.ROOT
BASE = ROOT / "examples/fixed"
BOOK = BASE / "Permissions.lean"


def source(name, *, mutable):
    # Both payment methods have the very same wire signature. The projection
    # onto the target field must decide which verified image serves a call.
    collect = """  external collect(n : uint256) => do
    requireTrue s.book Asset.transferFrom(msg.sender, msg.self, n)
    update s { last = n }
""" if mutable else ""
    return ((BASE / "Portfolio.lean").read_text().replace("Portfolio", name)
            .replace("state counter,", "state counter, book,")
            .replace("asset : address", "ledger : address, asset : address")
            .replace("token := asset", "book := ledger, token := asset")
            .replace("  view balanceOf(", "  view allowance(address, address) : uint256\n  view balanceOf(")
            .replace("  view cash()", "  view remaining() : uint256 => "
                     "readFrom s.book Asset.allowance(msg.sender, msg.self)\n  view cash()")
            .replace("  external deposit(", collect + "  external deposit("))


def item(path, folder):
    text = path.read_text()
    files = views.generate_package("build", path, folder / "probe", "native", text, mixed_built=True)
    return text, path.stem, files


def check(folder, *, anvil=False):
    path = folder / "MixedRoles.lean"
    path.write_text(source(path.stem, mutable=True))
    count = BASE / "Count.lean"
    client, peer, book = (folder / key for key in ("client", "peer", "provider"))
    clients = [(p.read_text(), p.stem, views.run("build", p, dst, "native"))
               for p, dst in ((path, client), (count, peer))]
    record = account_package.run("build", BOOK, book)
    out = folder / "Joined.lean"
    command = [sys.executable, ROOT / "scripts/hence_alpha.py", "link-roles", path, client,
               "--token", "token", "--account", "book", BOOK, book, "--peer", "counter", count, peer,
               "--trust", "native", "--out", out]
    subprocess.run(command, check=True)
    proof = out.read_text()
    assert proof.count("Remote.TotalImage.scanned") == 2
    for clause in ("Timed.Calls.AccountAnswers s.book role1", "AccountPeer.law Book1.code",
                   "Timed.Calls.TokenAnswers s.token role2", "Timed.Calls.GetterAnswers s.counter role0",
                   "Timed.AccountHistory", "Book1.Checked", "AccountPeer.Role role1", "TokenPeer.Effects role2",
                   "Timed.BoundAnswers", "Timed.BoundRoles", "Timed.ThreadedRoles", "Timed.TotalWithChecks"):
        assert clause in proof, clause
    assert "Timed.TokenHistory " not in proof
    receipt = json.loads(out.with_name(out.name + ".trust.json").read_text())
    assert receipt["sourceProofSHA256"] == hashlib.sha256(out.read_bytes()).hexdigest()
    assert {a["provider"] for a in receipt["additional"]} == {"native_decide"}
    assert any("RoleLink.account1." in a["name"] for a in receipt["additional"])
    for i in (1, 2):
        assert any(f"RoleLink.serves{i}." in a["name"] for a in receipt["additional"])
    print("Matched a getter and payment to the book and a second payment to the token")

    fields = ["counter", "book", "token"]
    token = (roles.literal(roles.DEFAULT / "token.creation.hex"),
             roles.literal(roles.DEFAULT / "token.runtime.hex"))
    books = [(BOOK.stem, record)]
    both, _ = roles.replay(clients, fields, None, "native", accounts=books * 2)
    assert "AccountPeer.Role role1" in both and "AccountPeer.Role role2" in both
    assert "Timed.AccountHistory" in both and "Book2." not in both
    print("Two roles bound the same provider with independent initial states")

    read = folder / "ReadRoles.lean"
    read.write_text(source(read.stem, mutable=False))
    clients[0] = item(read, folder)
    static, _ = roles.replay(clients, fields, token, "native", accounts=books)
    for clause in ("Timed.TokenRoutes", "Timed.TokenHistory", "Timed.TokenThread", "Timed.BoundTokenEffects"):
        assert clause in static, clause
    print("Preserved the full token certificate when accounts are only read")

    swap = item(BASE / "MeasuredSwap.lean", folder)
    mixed, _ = roles.replay([swap], ["asset", "output"], token, "native", accounts=books)
    assert "Timed.AccountHistory" in mixed and "Timed.TokenHistory " not in mixed
    print("Verified the Accounts read, write, read and ERC20 payment in one exchange")
    if anvil:
        from allowance_fixture import chain
        from test_fixed_measured_swap import exercise
        image = folder / "MeasuredSwap"
        image.mkdir()
        for name in ("creation.hex", "runtime.hex"):
            (image / name).write_text(swap[2][name])
        with chain.anvil() as rpc:
            exercise(rpc, image, book=book)

    wrong = BASE / "Shares.lean"
    rejected(lambda: roles.replay(clients, fields, token, "native", accounts=[(wrong.stem, provider(wrong))]),
             "Accounts getter ABI mismatch at book")
    rejected(lambda: roles.link(path, client, [], ["book"], accounts=[("book", BOOK, book)]), "unique field")
    fresh = folder / "Invalid.lean"
    (book / "runtime.hex").write_text("00\n")
    result = subprocess.run([*command[:-1], fresh], text=True, capture_output=True)
    assert result.returncode and "differs from local compilation" in (result.stdout + result.stderr)
    assert not fresh.exists() and not fresh.with_name(fresh.name + ".trust.json").exists()
    print("Rejected wrong getter, duplicate field and modified package without publishing")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    with TemporaryDirectory() as tmp:
        check(Path(tmp), anvil=args.anvil)
