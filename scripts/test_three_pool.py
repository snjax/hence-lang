"""Exercise the independent ThreePool package verifier and its rejection paths."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import argparse

import verify_three_pool as pool
from test_market import rejected
from test_three_pool_rebuild import check_linked_trust


def checked_rate(files, source, package):
    changed = files[pool.PUBLIC].replace(b"feeDeadline = 0", b"ownerDeadline = 0")
    assert changed != files[pool.PUBLIC]
    rejected(lambda: pool.certify({**files, pool.PUBLIC: changed}), "Packaged DSL differs")
    for before, after in ((b"coins[i]", b"balances[i]"), (b"killed = true", b"killed = false"),
                          (b"timestamp < killDeadline", b"timestamp < ownerDeadline"),
                          (b"dx, false)", b"dx, true)"),
                          (b"fee = futureFee", b"fee = futureAdminFee"),
                          (b"feeDeadline <= block.timestamp", b"feeDeadline < block.timestamp"),
                          (b"emit NewAdmin(futureOwner)", b"emit NewAdmin(owner)"),
                          (b"pay(i, amount)", b"pay(i, i)"),
                          (b"balances[i] = funds(i)", b"balances[i] = adminBalance(i)"),
                          (b"current * maxAmpChange", b"target * maxAmpChange"),
                          (b"pay(j, dy)", b"pay(i, dy)"),
                          (b"dy + admin", b"dy - admin"),
                          (b"issue(net.shares)", b"issue(totalSupply())")):
        redirected = files[pool.PUBLIC].replace(before, after)
        assert redirected != files[pool.PUBLIC]
        rejected(lambda: pool.certify({**files, pool.PUBLIC: redirected}), "Packaged DSL differs")
    # Keep the ABI and the packaged source intact. A faulty generator that
    # substitutes a different reset target must also fail inside Lean.
    binding = pool.rate_binding
    with patch.object(pool, "rate_binding", side_effect=lambda raw, _: binding(raw, changed)):
        rejected(lambda: pool.certify(files), "publicSource = DSL.ThreePool.publicBytes")
    # Same rational number, different overflow boundary. A valid parsed
    # replacement must not certify the reference image, even without load().
    rate = b"contract ThreePool { checked lpRate(x: Nat) = (1 + 2) * x / (2 * 4) }"
    assert pool.parse_rate(rate) == (3, 8)
    (source / pool.RATE).write_bytes(rate)
    (package / pool.RATE).write_bytes(rate)
    priced = pool.load(source, package)
    assert pool.certify(priced) == files["abi.json"]
    changed = rate.replace(b"(1 + 2) * x / (2 * 4)", b"6 * x / 16")
    assert pool.parse_rate(changed) == (6, 16)
    (package / pool.RATE).write_bytes(changed)
    rejected(lambda: pool.load(source, package), "Packaged DSL differs")
    rejected(lambda: pool.certify({**priced, pool.RATE: changed}), "rfl")
    # A forged proposal matching the deployed constants must still fail on
    # the re-parsed source bytes, even when its generated code would match.
    with patch.object(pool, "parse_rate", return_value=(3, 8)):
        rejected(lambda: pool.certify({**priced, pool.RATE: changed}), "decide")
    # Same rate, different public methods. Even a forged build hint
    # must not allow this declaration to certify a 38-method runtime.
    extra = rate.replace(b"}", b"external view started() = initialTime }")
    with patch.object(pool, "parse_config", return_value=(3, 8, (), (5000000000, 10000000000, 259200, 10000000000, 0, 10**12))):
        rejected(lambda: pool.certify({**priced, pool.RATE: extra}), "rfl")
        policy = rate.replace(b"{", b"{ const maxFee = 4999999999 ")
        rejected(lambda: pool.certify({**priced, pool.RATE: policy}), "decide")
        charge = rate.replace(b"}", b"checked charge(a: UInt, b: UInt) = a * b / 20000000000 }")
        rejected(lambda: pool.certify({**priced, pool.RATE: charge}), "decide")
        rounded = rate.replace(b"}", b"checked charge(a: UInt, b: UInt) = (a * b + 9999999999) / 10000000000 }")
        rejected(lambda: pool.certify({**priced, pool.RATE: rounded}), "decide")
        units = rate.replace(b"{", b"{ const pairedDecimals = 8 ")
        rejected(lambda: pool.certify({**priced, pool.RATE: units}), "decide")
        adjusted = rate.replace(b"}", b"checked swapOutput(delta: UInt) = delta - 2 }")
        rejected(lambda: pool.certify({**priced, pool.RATE: adjusted}), "decide")
    print("Checked commuted lpRate and rejected forged rate, charge, swapOutput, views, units and proposal policy", flush=True)


def selected_formulas(files, folder):
    """Compile from both supplied byte strings and replay the shipped, edited sources."""
    source = folder / "sources"
    source.mkdir()
    for name in pool.SOURCES:
        (source / name).write_bytes(files[name])
    edits = pool.read(pool.FORMULAS / "factored", pool.RECURRENCES)
    (source / "Invariant.hence").write_bytes(edits["Invariant.hence"])
    rejected(lambda: pool.approved(source), "Reserve.hence")
    reserve = source / "Reserve.hence"
    reserve.write_bytes(edits["Reserve.hence"])
    proposed = pool.emit(source)
    assert all(proposed[n] == data and data != files[n] for n, data in edits.items())
    assert all(proposed[k] == files[k] for k in pool.IMAGES)
    proposed["abi.json"] = files["abi.json"]
    package = folder / "package"
    package.mkdir()
    for name, data in proposed.items():
        (package / name).write_bytes(data)
    checked = pool.load(source, package)
    assert pool.certify(checked) == files["abi.json"]
    rejected(lambda: pool.load(pool.APPROVED, package), "Packaged DSL differs")
    checked_rate(files, source, package)
    # Both changes parse. A changed operation must affect code generation
    # and the old image cannot be certified against the changed recurrence.
    bad = edits["Reserve.hence"].replace(b"2 * r", b"3 * r")
    reserve.write_bytes(bad)
    assert pool.emit(source)["runtime.hex"] != files["runtime.hex"]
    rejected(lambda: pool.certify({**checked, "Reserve.hence": bad}), "decide")
    wrong = edits["Invariant.hence"].replace(b"4 * product", b"5 * product")
    rejected(lambda: pool.certify({**checked, "Invariant.hence": wrong}), "decide")
    print("Reused both loop schedules for equivalent edits and rejected two coefficient changes", flush=True)


def rebuild_controls():
    """Reject bad destinations and foreign sources before generating code."""
    with (TemporaryDirectory(dir=pool.verify.WORK) as tmp,
          patch.object(pool, "emit", side_effect=AssertionError("unexpected generation")),
          patch.object(pool, "build", side_effect=AssertionError("unexpected build"))):
        root = Path(tmp)
        folder = root / "Pool"
        proof = root / "Linked.lean"
        for name, data in pool.read(pool.APPROVED, pool.SOURCES).items():
            (root / name).write_bytes(data)
        rejected(lambda: pool.run(root, folder, rebuild=True), "local ThreePool DSL")
        rejected(lambda: pool.run(pool.APPROVED, folder, rebuild=True, link=folder / "X"), "outside")
        for conflict in (folder, proof, proof.with_suffix(".lean.trust.json")):
            conflict.write_bytes(b"unchanged")
            try:
                pool.run(pool.APPROVED, folder, rebuild=True, link=proof)
            except FileExistsError as exc:
                assert exc.args[0] == conflict
            else:
                raise AssertionError(f"Accepted existing output {conflict}")
            assert conflict.read_bytes() == b"unchanged"
            conflict.unlink()
    print("Rejected non-local rebuilds and occupied output paths before code generation", flush=True)


def controls(package):
    files = pool.load(pool.APPROVED, package)
    for name, old, new in (
        ("creation.hex", b"9111600b57", b"9110600b57"),
        ("runtime.hex", b"0x5f5c", b"0x5f5b"),
    ):
        changed = files[name].replace(old, new, 1)
        if changed == files[name]:
            raise AssertionError(f"Control did not mutate {name}")
        rejected(lambda: pool.certify({**files, name: changed}), "decide")
        print(f"Lean rejected {name}", flush=True)
    topic = files[pool.PUBLIC].replace(b"event AddLiquidity(indexed address", b"event AddLiquidity(address", 1)
    assert topic != files[pool.PUBLIC]
    rejected(lambda: pool.certify({**files, pool.PUBLIC: topic}), "decide")
    print("Lean rejected a changed event topic layout", flush=True)
    # Bypass the inventory comparison and exercise the statement itself.
    for name in pool.RECURRENCES:
        bad = files[name].replace(b"255", b"254", 1)
        assert bad != files[name]
        rejected(lambda: pool.certify({**files, name: bad}), "decide")
        print(f"Lean rejected a changed iteration limit in {name}", flush=True)
    rejected(lambda: pool.certify({**files, "abi.json": b"[]"}), "ABI differs")
    with TemporaryDirectory(dir=pool.verify.WORK) as tmp:
        folder = Path(tmp)
        for name, data in files.items():
            (folder / name).write_bytes(data)
        for name in (*pool.SOURCES, *pool.RECURRENCES, pool.RATE):
            (folder / name).write_bytes(files[name] + b"\n")
            rejected(lambda: pool.load(pool.APPROVED, folder), "Packaged DSL differs")
            (folder / name).write_bytes(files[name])
        (folder / "Certificate.lean").write_text("unexpected")
        rejected(lambda: pool.load(pool.APPROVED, folder), "Unexpected package contents")
    print("Rejected altered ABI, source changes and extraneous module", flush=True)


def peer_controls(package, proof, *, native_images=False):
    check_linked_trust(proof, native_images)
    files = pool.load(pool.APPROVED, package)
    lp, coin = (pool.peer_image(pool.ROOT / f"backend/{n}.runtime.hex") for n in ("curve_lp", "token"))
    rejected(lambda: pool.run(pool.APPROVED, package, native_images=True), "requires --link-peers")
    rejected(lambda: pool.request(files, native_images=True), "requires --link-peers")
    expected, base = pool.request(files, peers=(lp, coin))
    statement, fast = pool.request(files, peers=(lp, coin), native_images=True)
    init, runtime = pool.images(files)
    assert init.endswith(runtime)
    body = pool.literal("body", runtime)
    full = pool.literal("boot", init) + "\n" + body
    prefix = list(init[:-len(runtime)])
    compact = body + f"\ndef boot : EVM.Bytes := {prefix} ++ body\n"
    assert full in expected and statement == expected.replace(full, compact)
    assert "IR.FixedEntry.TailIndependent body DSL.ThreePool.abi.methods" in expected
    assert "ThreePool.staticTail (by native_decide)" in base
    assert base.count("native_decide") == 2
    # Only the four byte comparisons may change. All source equations remain
    # checked by the kernel, even with native image checks.
    assert fast.count("(by decide +kernel)") == 7
    assert "publicSource = DSL.ThreePool.publicBytes := (by decide +kernel)" in fast
    assert "Adjustment.realizes DSL.ThreePool.Math.outputRule (by decide +kernel)" in fast
    assert fast == base.replace(":= by decide +kernel", ":= by native_decide")
    assert fast.count("native_decide") == 6
    assert "native_decide" not in pool.request(files)[1]
    rejected(lambda: pool.run(pool.APPROVED, package, coin=proof), "require --link-peers")
    rejected(lambda: pool.run(pool.APPROVED, package, link=package / "bad"), "outside")
    with TemporaryDirectory(dir=pool.verify.WORK) as tmp:
        path = Path(tmp) / "bad.hex"
        for data in (b"", b"0x0", b"ff ff", b"0x00zz", b"0x00\n\n"):
            path.write_bytes(data)
            rejected(lambda: pool.peer_image(path), "Malformed peer")
        out = Path(tmp) / "Wrong.lean"
        def mutate(code):
            return code[:-1] + bytes([code[-1] ^ 1])
        def reject_images(inputs, peers):
            rejected(lambda: pool.certify(inputs, peers=peers, out=out, native_images=native_images),
                     "native_decide" if native_images else "decide")
            assert not out.exists() and not out.with_suffix(".lean.trust.json").exists()
        for peers in ((mutate(lp), coin), (lp, mutate(coin))):
            reject_images(files, peers)
        if native_images:
            for key, image in zip(pool.IMAGES, pool.images(files)):
                bad = b"0x" + mutate(image).hex().encode() + b"\n"
                changed = {**files, key: bad}
                # Different suffixes must both remain fully specified.
                assert pool.request(changed, peers=(lp, coin), native_images=True)[0] == \
                    pool.request(changed, peers=(lp, coin))[0]
                reject_images(changed, (lp, coin))
            # Tampering only with the prefix must stay visible in the compact representation.
            bad = bytes([init[0] ^ 1]) + init[1:]
            changed = {**files, "creation.hex": b"0x" + bad.hex().encode() + b"\n"}
            assert " ++ body\n" in pool.request(changed, peers=(lp, coin), native_images=True)[0]
            reject_images(changed, (lp, coin))
    print("Lean rejected altered LP and coin code. Peer report and input checks passed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", nargs="?", type=Path)
    parser.add_argument("--peers", action="store_true", help="also check the linked LP and token images")
    parser.add_argument("--native-images", action="store_true",
                        help="with --peers, test the four native image checks and audit")
    args = parser.parse_args()
    if args.native_images and not args.peers:
        parser.error("--native-images requires --peers")
    pool.verify.WORK.mkdir(exist_ok=True)
    rebuild_controls()
    with TemporaryDirectory(dir=pool.verify.WORK) as tmp:
        package = args.package or Path(tmp) / pool.LABEL
        proof = Path(tmp) / "Linked.lean" if args.peers else None
        pool.run(pool.APPROVED, package, export=args.package is None, link=proof, native_images=args.native_images)
        if proof:
            peer_controls(package, proof, native_images=args.native_images)
        selected_formulas(pool.load(pool.APPROVED, package), Path(tmp))
        controls(package)


if __name__ == "__main__":
    main()
