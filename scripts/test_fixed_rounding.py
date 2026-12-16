"""Replay a checked ceiling on a remote word, including the zero divisor."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fixed_views as compiler
from backend import fixed_rounding, fixed_sends, fixed_update_image, fixed_updates
from fixed_fixture import fixed_builds


def row():
    def temp(index):
        return ["temp", index]

    n, d, one = temp(0), ["arg", 0], ["lit", 1]
    before = [
        ["div", n, d], ["mul", temp(1), d], ["sub", n, temp(2)],
        ["add", temp(3), one], ["div", one, temp(4)], ["sub", one, temp(5)],
        ["add", temp(1), temp(6)]]
    send = dict(target=0, tag=0xa9059cbb, args=["sender", "temp7"], before=before)
    return dict(name="split", target=0, tag=0x70a08231, types=["uint256"], args=["self"],
                reads=[0], following=[send], writes=[])


def plans():
    call = fixed_sends.Send.parse(row())
    out = fixed_rounding.compact(call)
    assert out.following[0].before == (["divUp", ["temp", 0], ["arg", 0]],)
    assert out.following[0].args == ("sender", "temp1")
    assert fixed_sends.Send.parse(row()) == call
    for i in range(1, 7):
        for use in ("arg", "write", "guard", "effect"):
            data = row()
            if use == "arg":
                data["following"][0]["args"].append(f"temp{i}")
            elif use == "write":
                data["writes"] = [[2, f"temp{i}"]]
            elif use == "guard":
                data["following"][0]["before"].append(["lt", ["temp", i], ["temp", 7]])
            else:
                data["effect"] = dict(tests=[["lt", ["temp", 0], ["temp", 7]]],
                                      writes=[[1, ["temp", i]]], logs=[])
            c = fixed_sends.Send.parse(data)
            assert fixed_rounding.compact(c) is c

    data = row()
    data["following"][0]["before"][3][2] = ["lit", 2]
    c = fixed_sends.Send.parse(data)
    assert fixed_rounding.compact(c) is c
    data = row()
    data["following"][0]["before"] = [["divUp", ["temp", 0], ["arg", 0]]]
    data["following"][0]["args"][-1] = "temp1"
    try:
        fixed_sends.Send.parse(data)
    except ValueError as e:
        assert "intermediate" in str(e)
    else:
        raise AssertionError("internal instruction accepted in a DSL plan")

    # Renumber across a second read and through the commit after the last CALL.
    data = row()
    data["reads"].append(1)
    data["following"].append(dict(target=0, tag=123, args=["temp8", "temp7"]))
    data["effect"] = dict(tests=[["add", ["temp", 7], ["temp", 8]]],
                          writes=[[1, ["temp", 9]]], logs=[])
    c = fixed_rounding.compact(fixed_sends.Send.parse(data))
    assert c.following[-1].args == ("temp2", "temp1")
    assert c.effect["tests"] == [["add", ["temp", 1], ["temp", 2]]]
    assert c.effect["writes"] == [[1, ["temp", 3]]]


def replay_images():
    def build(**kw):
        return fixed_update_image.compile_runtime(fixed_updates.Updates([]),
            methods={"split": (0xdbceb005, 1, False)}, sends=[row()], **kw)

    fast = build()
    with patch.object(fixed_rounding, "compact", lambda c: c):
        old = build()
    assert fast.round_up and not old.round_up and len(fast.code) < len(old.code)
    for image in (old, fast):
        assert build(match_code=image.code) == image


def replay(tmp):
    source = tmp / "MiniRound.lean"
    source.write_text("""import FormalEVM.DSL.Fixed.CheckedMax
import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  view balanceOf(address) : uint256
  external transfer(address, uint256) : bool
}

contract MiniRound (s, msg) {
  state vault : address
  constructor(token : address) => return { vault := token }
  external split(d : uint256) => do
    let n ← readFrom s.vault Asset.balanceOf(msg.self)
    let q ← checkedMin (n ≤ q * d)
    requireTrue s.vault Asset.transfer(msg.sender, q)
    unchanged s
}
""")
    files = compiler.run("build", source, tmp / "split", "native")
    assert "foldRoundUp" in files["Certificate.lean"]
    # Keep the same DSL and generate fresh proof hints for a different comparison.
    emit = fixed_updates.requirements

    def altered(*args, **kw):
        for part in emit(*args, **kw):
            yield part.replace("MUL LT ADD", "MUL GT ADD")

    with patch.object(fixed_updates, "requirements", altered):
        bad = tmp / "bad"
        try:
            compiler.run("build", source, bad, "native")
        except SystemExit as e:
            if "Certificate.lean" not in str(e):
                raise
            assert not bad.exists()
        else:
            raise AssertionError("accepted a reversed rounding comparison")


if __name__ == "__main__":
    plans()
    replay_images()
    with fixed_builds("DSL.Fixed.Peer"), TemporaryDirectory() as tmp:
        replay(Path(tmp))
    print("Checked ceiling fusion, private bindings, archive and Lean mutation OK")
