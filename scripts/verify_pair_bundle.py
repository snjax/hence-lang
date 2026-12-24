"""Rebuild a Fixed pair-table certify bundle in a trusted checkout.

Supply an independently trusted source, rules, request scope and profile. The candidate
directory is only compared as data, never used as a Lean or Python input.
"""
import argparse
from contextlib import redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import stat
import subprocess
from tempfile import TemporaryDirectory

import auto_trust
from hence_alpha import method_weights
import fixed_certify
import fixed_rules
import fixed_views


def compare(reference, candidate):
    """Visit only names in the fresh tree. Never follow links or parse candidate bytes."""
    def visit(directory, fd):
        paths = {p.name: p for p in directory.iterdir()}
        names = set(os.listdir(fd))
        for name in sorted(paths.keys() | names):
            label = (directory / name).relative_to(reference)
            if name not in paths:
                raise ValueError(f"unexpected entry {label}")
            if name not in names:
                raise ValueError(f"missing entry {label}")
            path = paths[name]
            mode = os.stat(name, dir_fd=fd, follow_symlinks=False).st_mode
            if path.is_dir():
                if not stat.S_ISDIR(mode):
                    raise ValueError(f"expected a regular directory at {label}")
                child = os.open(name, flags | os.O_DIRECTORY, dir_fd=fd)
                try:
                    visit(path, child)
                finally:
                    os.close(child)
            else:
                if not stat.S_ISREG(mode):
                    raise ValueError(f"expected a regular file at {label}")
                data = path.read_bytes()
                with os.fdopen(os.open(name, flags, dir_fd=fd), "rb") as stream:
                    if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode) or stream.read(len(data) + 1) != data:
                        raise ValueError(f"{label} differs from independent rebuild")

    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    root = os.open(candidate, flags | os.O_DIRECTORY)
    try:
        visit(reference, root)
    finally:
        os.close(root)


def role_claims(path, tokens, distinct, products=(), funded=False):
    if path is None:
        return tokens, distinct, products, (), funded
    if tokens or distinct or products or funded:
        raise ValueError("--rules cannot be combined with --token, --distinct, --product or --funded")
    claims = fixed_rules.read(path)
    if not claims.tokens:
        raise ValueError("--rules requires token FIELD")
    if claims.query is not None or claims.posts or claims.sends:
        raise ValueError("pair storage does not support measure, post or sends rules")
    return claims.tokens, claims.distinct, claims.products, claims.liquidity, claims.funded


def verify(source, bundle, *, trust=None, tokens=(), distinct=(), products=(), funded=False, pair_scope=None, rules=None,
           expected_calls=None, call_weights=None, allow_constructor_suffix=False,
           guarded=True, zero_transfer_percent=0, mixed_jumps=False, compact_debits=False,
           fuse_widths=False, compact_indexed=False, compact_pairs=False, place_methods=False, call_history=None,
           skip_unlimited=False, optimize=False):
    if bundle.is_symlink() or not bundle.is_dir():
        raise ValueError("expected the certify output directory, without symlinks")
    candidate = bundle.resolve()
    for path in (source, pair_scope, rules, call_history):
        if path is not None and (path.parent.resolve().is_relative_to(candidate) or
                                 path.resolve().is_relative_to(candidate)):
            raise ValueError("trusted inputs must be supplied independently of the bundle")
    if optimize:
        for hint, enabled in (("direct-entry", not guarded), ("compact-indexed", compact_indexed),
                              ("compact-debits", compact_debits), ("compact-pairs", compact_pairs),
                              ("mixed-jumps", mixed_jumps), ("fuse-widths", fuse_widths),
                              ("place-methods", place_methods)):
            if enabled:
                raise ValueError(f"--optimize cannot be combined with --{hint}")
    if call_history is not None:
        if call_weights is not None:
            raise ValueError("choose either --call-weight or --call-history")
        # The optimizer uses ordered arguments and senders to predict finite allowance writes.
        reader = fixed_views.call_rows if optimize else fixed_views.call_counts
        call_history = reader(call_history)
    if expected_calls is not None and expected_calls < 0:
        raise ValueError("--expected-calls must be nonnegative")
    tokens, distinct, products, liquidity, funded = role_claims(rules, tokens, distinct, products, funded)
    if not tokens and pair_scope is None:
        raise ValueError("supply --token FIELD, --rules FILE or --pair-scope REQUESTS.json")
    with TemporaryDirectory() as tmp:
        snapshot = Path(tmp) / source.name
        snapshot.write_bytes(source.read_bytes())
        if not fixed_views.pair_layout(snapshot.read_text()):
            raise ValueError("expected a Fixed source with a UInt[address,address] field")
        reference = Path(tmp) / "reference"
        # Do not announce success on a temporary result before comparison.
        with redirect_stdout(StringIO()):
            fixed_certify.certify(snapshot, reference, None, trust=trust, tokens=tokens, distinct=distinct,
                                  products=products, liquidity=liquidity, funded=funded,
                                  pair_scope=pair_scope, expected_calls=expected_calls, call_weights=call_weights,
                                  guarded=guarded, zero_transfer_percent=zero_transfer_percent,
                                  mixed_jumps=mixed_jumps, compact_debits=compact_debits,
                                  fuse_widths=fuse_widths, compact_indexed=compact_indexed,
                                  compact_pairs=compact_pairs, place_methods=place_methods, skip_unlimited=skip_unlimited,
                                  call_history=call_history, optimize=optimize,
                                  allow_constructor_suffix=allow_constructor_suffix)
        compare(reference, bundle)
        proof = "RoleLink" if tokens else "PairScope"
        assumptions = json.loads((reference / "package/assumptions.json").read_bytes())
    print(f"Verified {source.stem} package and {proof}.lean by exact rebuild (trust {trust or 'kernel'}).")
    print("Finite direct calls after successful creation at a non-precompile address.")
    print("Callback isolation covers nested calls even on rollback. Reentry is blocked during "
          "mutations. External views under STATICCALL preserve the entry ledger.")
    if pair_scope is not None:
        print("Key separation covers only pairs inferred from the supplied requests.")
    else:
        print("Requires LP.Separate and PairHistory.Covers for all accessed pairs.")
    if tokens:
        print("Installed runtime code must match the pinned ERC20 at " + ", ".join(tokens) + ". Calls can revert.")
        print("Balance equations require initially represented token states and separated token keys.")
        for left, right in distinct:
            print(f"Successful creation implies {left} ≠ {right}.")
        if products or liquidity:
            print(f"Rebuilt {len(products)} product and {len(liquidity)} liquidity rules.")
        if funded:
            print("Rebuilt conditional frame gas bounds for token methods. See Calls.Ready and schedule.")
    elif assumptions["profile"] == "abi-only":
        print("External contracts are ABI-only. Requires Coverage.SupportedSeries.")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("source", type=Path, help="trusted Fixed Namespace.lean")
    parser.add_argument("bundle", type=Path, help="complete certify output, including package/")
    parser.add_argument("--engine", choices=("fixed",), default="fixed")
    parser.add_argument("--trust", choices=auto_trust.POLICIES, help="same policy as certify, default kernel")
    parser.add_argument("--token", action="append", metavar="FIELD", default=[], help="pin repository ERC20 in field")
    parser.add_argument("--distinct", action="append", nargs=2, metavar=("LEFT", "RIGHT"), default=[])
    parser.add_argument("--product", action="append", nargs=5, default=[],
                        metavar=("METHOD", "INPUT", "OUTPUT", "FEE", "SCALE"))
    parser.add_argument("--funded", action="store_true", help="require conditional gas bounds for token methods")
    parser.add_argument("--rules", action="append", type=Path, metavar="FILE",
                        help="trusted token, distinct, product, liquidity and funded clauses")
    parser.add_argument("--pair-scope", type=Path, metavar="REQUESTS.json", help="trusted list of direct calls")
    parser.add_argument("--optimize", action="store_true", help="reproduce automatic Fixed layout selection")
    parser.add_argument("--expected-calls", type=int, metavar="N")
    parser.add_argument("--call-history", type=Path, metavar="REQUESTS.json")
    parser.add_argument("--call-weight", action="append", metavar="METHOD=N")
    parser.add_argument("--place-methods", action="store_true", help="price shared block placement")
    parser.add_argument("--compact-pairs", action="store_true", help="share pair read exits and hash constants")
    parser.add_argument("--skip-unlimited", action="store_true", help="skip redundant unlimited allowance writes")
    parser.add_argument("--compact-indexed", action="store_true", help="price shared log and getter tails")
    parser.add_argument("--fuse-widths", action="store_true", help="share width checks for local addresses")
    parser.add_argument("--compact-debits", action="store_true", help="check balances before subtraction")
    parser.add_argument("--mixed-jumps", action="store_true", help="price compact linear dispatch")
    parser.add_argument("--direct-entry", action="store_true", help="require local direct entry")
    parser.add_argument("--zero-transfer-percent", type=int, metavar="PCT", default=0)
    parser.add_argument("--allow-constructor-suffix", action="store_true")
    args = parser.parse_args()
    if args.rules and len(args.rules) != 1:
        parser.error("specify --rules only once")
    try:
        verify(args.source, args.bundle, trust=args.trust, tokens=args.token, distinct=args.distinct,
               products=args.product, funded=args.funded, rules=args.rules[0] if args.rules else None,
               pair_scope=args.pair_scope, expected_calls=args.expected_calls, call_weights=method_weights(args.call_weight),
               guarded=not args.direct_entry, zero_transfer_percent=args.zero_transfer_percent,
               mixed_jumps=args.mixed_jumps, compact_debits=args.compact_debits,
               fuse_widths=args.fuse_widths, compact_indexed=args.compact_indexed,
               compact_pairs=args.compact_pairs, place_methods=args.place_methods, call_history=args.call_history,
               skip_unlimited=args.skip_unlimited, optimize=args.optimize,
               allow_constructor_suffix=args.allow_constructor_suffix)
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"verify_pair_bundle: {exc}\n")


if __name__ == "__main__":
    main()
