"""Build mixed Fixed runtimes and certify the local action subset.

The generated certificate starts with the linked bytes. Selectors, widths,
slots, guards, assignments and event arguments are rechecked against the public
Lean definitions. A mixed runtime exposes the action subset to the caller and
leaves getters and external queries for separate proofs.
"""
from dataclasses import dataclass, replace
from itertools import product
import json
from . import bucket, fixed, fixed_continuations, fixed_dispatch, fixed_formula, fixed_packed, fixed_placement, fixed_prefix, fixed_read_runs, fixed_remote, fixed_rounding, fixed_sends, fixed_sized, fixed_stack, fixed_updates, generate, lift


@dataclass(frozen=True)
class Runtime:
    code: bytes
    mode: str | int
    arms: tuple  # (selector, entry PC, body PC, calldata width) in DSL order
    action_indices: tuple[int, ...]
    bounded: bool = False
    remote_indices: tuple[int, ...] = ()
    encoding: str = "indexed"
    send_indices: tuple[int, ...] = ()
    dispatch_tags: tuple[int, ...] = ()
    round_up: bool = False
    guarded: bool = True

    @property
    def route_arms(self):
        """Physical selector order. Trace indices always refer to DSL order."""
        by_tag = {arm[0]: arm for arm in self.arms}
        return tuple(by_tag[tag] for tag in self.dispatch_tags) if self.dispatch_tags else self.arms

    @property
    def routing(self):
        """Lean Bucket.Plan fields shared by both certificate generators."""
        if self.mode not in bucket.MODES:
            raise ValueError("invalid routing mode")
        # Lean checks the exact compact width from the landing PC of each arm.
        encoding = "linear8" if self.encoding == "linearMixed" else self.encoding
        if encoding == "packed":
            sizes = [0] * self.mode
            for tag, _, _, width in self.arms:
                sizes[tag % self.mode] = width
            return f"mode := .divisor {self.mode}, encoding := .packed {sizes}"
        if encoding not in ("indexed", "absolute", "sizedAbsolute", "linear8", "linear16"):
            raise ValueError("invalid routing encoding")
        mode = f".divisor {self.mode}" if isinstance(self.mode, int) else "." + self.mode
        extra = "" if encoding == "indexed" else f", encoding := .{encoding}"
        if encoding == "sizedAbsolute":
            merged = [tag for tag, _, _, width in self.arms if tag % 256 == 0 and width > 4]
            extra += f" {merged}"
        return f"mode := {mode}{extra}"

    @property
    def body_pc(self):
        return tuple(body for _, _, body, _ in self.arms)

    def certificate(self, *, methods, storage, events, namespace="InstalledUpdates"):
        """Append to a module importing IR.Auto.UpdateReplay and the original endpoints.

        The all-actions case emits `certified` for the entire table. In the
        mixed case only `selected` is proved on `indices`; getters and queries need
        their own certificate for these same code, table and entry objects.
        """
        fixed.validate_names(methods, storage, events, namespace)
        hints = ",\n  ".join(lift.guarded(self.code, self.body_pc[i], arithmetic=True) for i in self.action_indices)
        pre = f"(Eventful.Ready (Words {storage}) {storage})" if self.bounded else f"(Fits {storage})"
        claim_type = "VerifiedAt " + pre if self.bounded else "Verified"
        if self.action_indices == tuple(range(len(self.arms))):
            claim = f"""theorem certified : IR.Auto.Update.{claim_type} code table {storage} {events} {methods} :=
  IR.Auto.Update.certify (pre := {pre}) indices traces entry destinations wiring rfl"""
        else:
            claim = f"""theorem selected : (pick {methods} indices).length = indices.length ∧
    ∀ d ∈ pick {methods} indices, WidthGuard.Linked code table
      {pre} (Eventful.Agrees {events} {storage}) d :=
  IR.Auto.Update.certifySelected (pre := {pre}) indices traces entry destinations wiring"""
        return f"""
namespace {namespace}
open Hence IR IR.Auto IR.Auto.FrameProof
set_option maxRecDepth 32000
set_option maxHeartbeats 80000000

{self.entry_certificate(methods)}
def indices : List Nat := {list(self.action_indices)}
def traces : List WidthGuard.Trace := [
  {hints}]

{claim}
    rfl (by verify_guard_paths) (by replay_updates {storage} with {events})

end {namespace}
"""

    def entry_certificate(self, methods):
        """Common proof of ABI routing for all body replay strategies."""
        fixed.validate_names(methods)
        entries = ", ".join(f"⟨{tag},{pc}⟩" for tag, pc, _, _ in self.route_arms)
        tags = [tag for tag, _, _, _ in self.arms]
        widths = [width for _, _, _, width in self.route_arms]
        mode = "" if self.guarded else " false"
        return f"""def code : EVM.Bytes := {list(self.code)}
def table : Bucket.Plan := {{ {self.routing}, methods := [{entries}], fallback := none }}
def rows : List FixedEntry.Row := table.methods.zip {widths}

theorem destinations : EVM.jumpdests code = {generate.jumpdests(self.code)} := by decide +kernel
theorem wiring : {methods}.map (fun d => FixedEntry.tag d.header) = {tags} := by decide +kernel
theorem entry : FixedEntry.Checked code table ({methods}.map DSL.Fixed.Endpoint.header) rows{mode} :=
  ⟨by verify_gated_router destinations,rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩"""


def _catalogue(updates, getters, methods, order, reads, calls):
    rows = {r["name"]: (r["selector"], len(r["types"]), False)
            for r in updates.rows.values()}
    for r in getters.rows:
        if methods is None or r.name not in methods or r.name in rows:
            raise ValueError(f"expected a unique getter selector for {r.name}")
        rows[r.name] = (methods[r.name][0], getters.arity(r), True)
    for r in reads:
        if methods is None or r.name not in methods or r.name in rows:
            raise ValueError(f"expected a unique remote selector for {r.name}")
        rows[r.name] = (methods[r.name][0], r.inputs, r.output is None)
    for r in calls:
        if methods is None or r.name not in methods or r.name in rows:
            raise ValueError(f"expected a unique call selector for {r.name}")
        rows[r.name] = (methods[r.name][0], len(r.types), False)
    if methods is not None and methods != rows:
        raise ValueError("endpoint plans disagree with the Fixed catalogue")
    names = tuple(order) if order is not None else getters.names + updates.names + tuple(r.name for r in (*reads, *calls))
    if len(names) != len(rows) or set(names) != set(rows):
        raise ValueError("order must list each endpoint exactly once")
    return {name: rows[name] for name in names}


def _prefix(targets, mode, width, absolute, guarded=True, wide=()):
    if not width:
        return bucket.prefix(targets, None, mode, gate=guarded, sized_arms=True, absolute=absolute)
    miss = (10 if guarded else 5) + (9 + width) * len(targets) + len(wide)
    gate = f"5f5c60{miss:02x}57" if guarded else ""
    code = bytearray.fromhex(gate + "5f3560e01c")
    for tag, pc in targets.items():
        code.extend(b"\x80\x63" + tag.to_bytes(4, "big"))  # DUP1 PUSH4 selector
        size = 2 if tag in wide else width
        code.extend((0x14, 0x5f + size))  # EQ PUSH1/2 destination
        code.extend(pc.to_bytes(size, "big"))
        code.append(0x57)
    return bytes(code) + bucket.refusal(None)


def _body_hint(code, methods, guarded):
    """Infer the only possible relocation base for an ordinary Fixed image.

    This is a rejection filter only. Even a hit must pass the ordinary linker
    (including dispatch policy) and then the Lean checker. No jump target or
    label address is imported from the package.
    """
    if code is None:
        return None
    tags = dict.fromkeys((tag for tag, _, _ in methods.values()), 0)
    start = 5 if guarded else 0
    widths = fixed_dispatch.linear_widths(code, len(tags), guarded=guarded)
    if widths:
        miss = start + 5 + sum(9 + w for w in widths)
        return bytes(miss + len(bucket.refusal(None))), miss
    # The six-byte prologue and PUSH32 table precede the four-byte index
    # expression. Bucket sizes and padding depend on membership, never order.
    pick = code[start + 38:start + 42]
    for mode in bucket.MODES:
        if bucket.front(mode, [])[6:10] != pick:
            continue
        for absolute in (True, False):
            try:
                stub = _prefix(tags, mode, 0, absolute, guarded)
                return stub, bucket.table_miss(guarded, absolute)
            except bucket.BranchOverflow:
                continue
    return None


def _link(body, methods, names, expected_calls, match_code, creation_plan, call_weights, guarded=True,
          mixed_jumps=False, place_methods=False, minimax_dispatch=False, price_headers=False, *, prices=None):
    tags = [tag for tag, _, _ in methods.values()]
    if not tags or len(set(tags)) != len(tags):
        raise ValueError("expected distinct method selectors in a nonempty table")
    prices = prices or fixed_dispatch.Pricing(methods, creation_plan, call_weights)
    width = 1 if len(tags) <= 3 else 0
    if width:
        mode = "high"
        bucket.groups(tags, mode, sized_arms=True)
    else:
        # CALLDATALOAD pads inputs shorter than four bytes with zeros.
        # A collision-free low-bit table with slot zero free rejects every
        # such input immediately. All real selectors take the cheapest
        # possible indexed path, with the same size as a perfect high table.
        low = bucket.groups(tags, "low", sized_arms=True)
        if not low[0] and all(len(group) <= 1 for group in low):
            mode = "low"
        else:
            mode = prices.mode(tuple(tags), False, sized_arms=True)
    if expected_calls is not None and (type(expected_calls) is not int or expected_calls < 0):
        raise ValueError("expected calls must be a nonnegative integer")

    if prices.weights is not None and expected_calls is None:
        expected_calls = sum(prices.weights.values())

    # Within a single body, only the length of the router and the rejection
    # destination affect the relocation fixed point. A new selector order or
    # bit slice still needs its own prefix. Never share across body variants.
    body = body.prepared().relocatable()
    layouts = {}

    def assemble(mode, width, order=tags):
        image = _assemble(body, methods, names, order, mode, width, guarded, mixed_jumps, layouts)
        if image[3] == "linearMixed" and match_code is None:
            # PUSH1 and PUSH2 cost the same at execution. Relocation also
            # changes zero bytes in the constructor, so price both images.
            wide = _assemble(body, methods, names, order, mode, 2, guarded, layouts=layouts)
            if len(wide[0]) <= 24576 and prices.deploy(wide[0]) < prices.deploy(image[0]):
                return wide
        return image

    default = assemble(mode, width)
    mismatch = match_code is not None and default[0] != match_code
    if fixed_dispatch.supported(len(tags)) and (expected_calls is not None or mismatch):
        return fixed_dispatch.choose(tags, default, assemble, prices, expected_calls, match_code,
                                     guarded=guarded, hybrid=place_methods, minimax=minimax_dispatch, price_headers=price_headers)
    if len(default[0]) > 24576:
        raise fixed_dispatch.RuntimeTooLarge("invalid runtime size")
    return default


def _assemble(body, methods, names, tags, mode, width, guarded=True, mixed_jumps=False, layouts=None):
    # Absolute jump destinations save a shift and need no padding. Only
    # the start of the last collision chain has to fit in one byte.
    absolute = not width
    wide = set()
    while True:
        try:
            stub = _prefix(dict.fromkeys(tags, 0), mode, width, absolute, guarded, wide)
        except bucket.BranchOverflow:
            if not absolute:
                raise
            absolute = False
            continue
        reject = len(stub) - len(bucket.refusal(None)) if width else bucket.table_miss(guarded, absolute)
        key = len(stub), reject
        if layouts is not None and key in layouts:
            data, arms, targets = layouts[key]
        else:
            data, labels, targets = bucket.fixed_layout(body, methods, stub, names, reject_pc=reject)
            arms = tuple((tag, labels[names[name]], labels[names[name]+".body"], 4 + 32*n)
                         for name, (tag, n, _) in methods.items())
            if layouts is not None:
                layouts[key] = data, arms, targets
        if width == 1:
            # Widening one immediate can push the next landing over PC 255.
            # Start narrow and relink until the set stops growing.
            needed = {tag for tag, pc in targets.items() if pc >= 256}
            if needed != wide:
                if not mixed_jumps or len(needed) == len(tags):
                    width, wide = 2, set()
                else:
                    wide = needed
                continue
        prefix = _prefix({tag: targets[tag] for tag in tags}, mode, width, absolute, guarded, wide)
        if len(prefix) != len(stub):
            raise ValueError("invalid runtime size")
        encoding = "absolute" if absolute else ("indexed", "linear8", "linear16")[width]
        if wide:
            encoding = "linearMixed"
        return prefix + data[len(stub):], mode, arms, encoding, tuple(tags)


def arm_gate(image, names, methods, name, checks="", *, local=False, direct=False):
    label = names[name]
    tag, n, view = methods[name]
    image.emit(bucket.fixed_gate(label, tag, n))
    image.emit(checks)
    if not view and not (local and direct):
        # Gated entry checks the transient word. A direct history keeps it zero.
        # A local body cannot yield to a callback, but an early TSTORE
        # still enforces the static exception before any business checks.
        image.emit("0 0 TSTORE" if local else "1 0 TSTORE")


def _body(updates, getters, methods, reads, calls, *, lock_local, reuse=True, inline_reads=False, compact=True,
          inline_calls=False, inline_mixed_reads=False, share_mixed=True, scale=True, simplify_div=True,
          live_targets=True, last_use=True, stage=False, batch=False, exit_owner=None, getter_layout=None, getter_owner=None,
          join_reads=False, reuse_args=True, prefixes=(), join_calls=None, mixed_slots=True, read_helpers=None,
          reuse_checks=True, cache_books=True, pair_effects=True, cache_args=True,
          retain_indexed=False, joins=None, direct=(), compact_debits=False, fuse_widths=False,
          defer_pairs=False, quotient=None, compact_sequences=False, guard_costs=None, size_keys=False,
          skip_unlimited=False, invert_max=False, open_getters=None):
    generate.OPS.setdefault("LOG1", 0xa1)
    image = generate.Image()
    # Only mutable methods that acquire the lock need a release.
    actions = len(calls) + sum(r.output is not None for r in reads)
    if lock_local:
        actions += sum(not row.get("ack") and not fixed_updates.needs_sequence(row) for row in updates.rows.values())
    # Merge identical trailing LOG sequences across local actions. The
    # payload, indexed topics and storage writes stay in each caller.
    uses = {}
    for name, row in updates.rows.items():
        if fixed_updates.needs_sequence(row):
            continue
        if (suffix := fixed_updates.final_event(row)) is not None:
            uses.setdefault((suffix, row.get("ack", False)), []).append(name)
    tails = {}
    for i, ((_, ack), owners) in enumerate(uses.items()):
        if len(owners) > 1:
            if lock_local and not ack:
                actions -= len(owners) - 1
            tails[owners[0]] = (f"event{i}", True)
            for owner in owners[1:]:
                tails[owner] = (f"event{i}", False)
    # Computed views use inline continuations and never jump to the shared reply.
    plain = [r for r in reads if r.result is None]
    remote_reply = not inline_reads and len(plain) > 1 and any(r.output is None for r in plain)
    # A local word return costs 5 bytes vs 6 + 3*n for a helper.
    # Prefer fallthrough at a tie. Shared STATICCALL paths require a
    # common reply label regardless of the number of local getters.
    ordinary = getters.ordinary
    shared_reply = remote_reply or len(ordinary.names) > 3
    # A release costs 4 bytes vs 5 + 3*n for a helper. At the end of
    # a CALL or an inline STATICCALL we can omit the final STOP.
    final_release = bool(calls or (len(reads) == 1 and reads[0].output is not None))
    shared_release = actions > 5 + int(final_release)
    # Local getter paths reach the exit with empty memory. The helper for
    # remote views can also arrive with argument words after the first.
    release = "0 0 TSTORE STOP"
    reply = "0 STORE 32 0 RETURN" if remote_reply else "0 STORE MSIZE 0 RETURN"
    if shared_release:
        image.emit(f"done: DEST {release}")
        release = "@done JUMP"
    if shared_reply and getter_layout is None:
        image.emit(f"reply: DEST {reply}")
        reply = "@reply JUMP"
    names = {name: f"arm{i}" for i, name in enumerate(methods)}

    def arm(name, checks=""):
        if open_getters is not None and name not in open_getters:
            checks = "0 TLOAD @reject JUMPI " + checks
        local = not lock_local and name in updates.rows and not fixed_updates.needs_sequence(updates.rows[name])
        delayed = "probe" in updates.rows.get(name, {})
        arm_gate(image, names, methods, name, checks, local=local, direct=delayed or name in direct)

    load = {"share_load": True} if getter_layout == "shared_load" else {}
    anchor = getter_layout in ("pair_load", "pair_load_late_index")
    if anchor:
        load.update(target="pairReply", owner=getter_owner)
        getters.emit_pairs(arm, image.emit, arg="4 LOAD", reject="@reject JUMPI",
                           fuse_widths=fuse_widths, target=load["target"], jump=getter_owner is not None)
    initial = ordinary if defer_pairs or anchor else getters
    # Moving indexed reads to the end can keep hot update labels below 256.
    if getter_layout == "pair_load_late_index":
        initial = fixed.Getters(tuple(r for r in ordinary.rows if r.count is None))
    if fuse_widths and isinstance(initial, fixed.PairGetters):
        load["fuse_widths"] = True
    initial.emit(arm, image.emit, arg="4 LOAD", reject="@reject JUMPI", reply=reply, **load)
    local_done = release if lock_local else "STOP"
    # A preceding LOG may have expanded memory past a single ABI word.
    ack_done = ("0 0 TSTORE " if lock_local else "") + "1 0 STORE 32 0 RETURN"
    schedule = {"stage": True} if stage else {}
    if fuse_widths and type(updates) is fixed_updates.Updates:
        schedule["fuse_widths"] = True
    for name in updates.names:
        done = ack_done if updates.rows[name].get("ack") else local_done
        if fixed_updates.needs_sequence(updates.rows[name]):
            # Sequence checks memory and stack before releasing the guard.
            done = "1 0 STORE 32 0 0 0 TSTORE RETURN" if updates.rows[name].get("ack") else "0 0 TSTORE STOP"
        if retain_indexed:
            schedule.update(retain_indexed=True, join=joins.get(name) if joins else None,
                            compact_debits=compact_debits, quotient=quotient, size_keys=size_keys,
                            skip_label=names[name] if skip_unlimited else None, invert_max=invert_max)
        updates.emit(name, arm, image.emit, reject="@reject JUMPI", done=done, event=tails.get(name),
                     **schedule)
    if getter_layout == "pair_load_late_index":
        indexed = fixed.Getters(tuple(r for r in ordinary.rows if r.count is not None))
        indexed.emit(arm, image.emit, arg="4 LOAD", reject="@reject JUMPI", reply=reply, **load)
    if defer_pairs and not anchor:
        getters.emit_pairs(arm, image.emit, arg="4 LOAD", reject="@reject JUMPI", fuse_widths=fuse_widths)
    fixed_remote.emit(reads, arm, image.emit, done=release, inline=inline_reads, compact=compact,
                      join=join_reads, reuse_args=reuse_args, prefixes=prefixes)
    fixed_sends.emit(calls, arm, image.emit, done=release, reuse=reuse, compact=compact,
                     inline=inline_calls, inline_mixed_reads=inline_mixed_reads, share_mixed=share_mixed,
                     scale=scale, simplify_div=simplify_div,
                     live_targets=live_targets, last_use=last_use, exit_owner=exit_owner, batch=batch,
                     prefixes=prefixes, join_calls=join_calls, mixed_slots=mixed_slots,
                     read_helpers=read_helpers, reuse_checks=reuse_checks,
                     cache_books=cache_books, pair_effects=pair_effects, cache_args=cache_args,
                     compact_sequences=compact_sequences, guard_costs=guard_costs)
    # Only remote traces replay STOP fetched beyond the last instruction.
    # Earlier inline releases must never fall through to the next method.
    if final_release and image.source[-4:] == ["0", "0", "TSTORE", "STOP"]:
        image.source.pop()
    return image, names


def _literal_keys(methods, updates, getters, expected, weights, match, zero_percent, *, size_keys=False):
    """Candidate savings per ordered-pair lookup, independent of source names.

    PUSH21 instead of PUSH1 PUSH1 SHL saves six gas at a cost of 17
    extra bytes. The new immediate contains twenty zeros. Use this
    first estimate to select hot sites. The linker subsequently prices
    all changes of PC, zero bytes, routing and memory in the full image.
    """
    # MSIZE 155 SHL costs eight gas and occupies four bytes. Folding it
    # saves one less gas and needs one more byte than the old expression.
    gain = 5 if size_keys else 6
    candidates = {n: gain for n in getattr(getters, "pairs", ())}
    if type(updates) is fixed_updates.Updates:
        for name, row in updates.rows.items():
            if "pairBase" in row and not row.get("errors"):
                candidates[name] = (gain * (100 - zero_percent) // 100
                                    if row["tests"] and fixed_updates.indexed_log(row) else gain)
    if not candidates:
        return {}
    if match is not None:
        # Each pair arm hashes exactly once in its own block. Decode the
        # choice in physical order, ignoring bytes inside PUSH constants.
        # No constant or address from the image enters the generated code.
        pc, sites = 0, []
        while pc < len(match):
            op = match[pc]
            if op == 0x20:
                sites.append(match[pc+1:pc+2] == b"\x74")
            pc += 1 + (op - 0x5f if 0x60 <= op <= 0x7f else 0)
        return tuple(sites) if any(sites) else ()
    counts = (fixed_dispatch.profile(methods, weights) if weights is not None
              else {tag: 1 for tag, _, _ in methods.values()})
    volume = sum(counts.values())
    calls = volume if expected is None else expected
    cost = (17 + int(size_keys)) * (200 + 16) - 20 * 12
    return {name: gain for name, gain in candidates.items()
            if calls * counts[methods[name][0]] * gain >= volume * cost}


def _fold_pair_keys(image, names, selected, reuse_window=False, *, size_keys=False, excluded=()):
    """Replace the exact key mask expression before label relocation."""
    arms = {label + ".body:": name for name, label in names.items()}
    order = iter(selected) if isinstance(selected, tuple) else None
    name = None
    folded = []
    for op in image.source:
        if op in arms:
            name = arms[op]
        if op == "OR" and folded[-4:] == ["KECCAK", "1", "161", "SHL"]:
            use_literal = next(order, False) if order is not None else name in selected
            if name in excluded:
                # Typed pair denials use a fixed two-word memory prefix.
                # Still consume the replay hint for this physical site.
                folded.append(op)
                continue
            if size_keys:
                # Each pair hash appends exactly two words to empty memory.
                # MSIZE supplies 32 for MSTORE, then 64 for KECCAK and the
                # bit-161 tag. This also frees the DUPs of the LOG window.
                if (folded[-7] != "STORE" or folded[-5] != "0" or
                        (folded[-8], folded[-6]) not in {("32", "64"), ("DUP3", "DUP3"),
                                                         ("DUP4", "DUP4"), ("DUP5", "DUP3")}):
                    raise ValueError("unexpected pair hash window")
                folded[-8] = folded[-6] = "MSIZE"
            if use_literal:
                folded[-3:] = [str(1 << 161)]
            elif size_keys:
                folded[-3:] = ["MSIZE", "155", "SHL"]
            elif reuse_window and folded[-8:-4] in (["DUP3", "STORE", "DUP3", "0"],
                                                   ["DUP4", "STORE", "DUP4", "0"],
                                                   ["DUP5", "STORE", "DUP3", "0"]):
                # KECCAK replaces the consumed spender with the hash.
                # Reuse the same DUP as for its 32-byte word offset.
                folded[-3:] = [folded[-8], "156", "SHL"]
        folded.append(op)
    image.source = folded


def _math_replay(calls):
    """Sequences supported by the arithmetic normalization rules in Lean."""
    return all("address" not in c.types and not (c.effect and c.effect["logs"]) for c in calls)


def compile_runtime(updates, *, getters=None, methods=None, order=None, remotes=None, sends=None,
                    expected_calls=None, match_code=None, creation_plan=None, call_weights=None,
                    zero_transfer_percent=0, guarded=True, mixed_jumps=False, compact_debits=False,
                    fuse_widths=False, compact_indexed=False, share_payments=False, compact_pairs=False, place_methods=False,
                    share_reads=False, retire_formula=False, place_getters=False, borrow_targets=False,
                    minimax_dispatch=False, compact_sequences=False, early_topic=False, price_headers=False, guard_args=False,
                    size_keys=False, packed_entry=False, stack_windows=False, sized_entry=False, skip_unlimited=False, invert_max=False,
                    allowance_mix=None, early_allowance=False, late_windows=True, sink_static=False,
                    reuse_amount=False):
    """Joint router with an optional gate for local-only histories. `methods` is fixed.load(...)[0] for mixed tables.

    `order` is the sequence of names from the source DSL, independent of the
    alphabetically sorted catalogue. The default order is getters, local updates,
    then remote reads. A remote plan has name, target slot, external tag,
    args (self/sender), and output slot (None for views).

    For 1–64 methods, call_weights maps public names and exact unknown
    selectors to nonnegative counts. They set the call mix and, unless
    expected_calls is explicit, the forecast volume. Without a forecast,
    inline external reads (including reads between calls) only if both
    runtime bytes and deploy gas are no worse. A forecast can amortize
    unsharing the strict CALL helper as well. For local methods, compare
    a shared load and return against inline exits. mixed_jumps also considers
    compact linear dispatch with a separate PUSH width per destination.
    compact_debits tests available funds before subtraction on indexed
    local moves and reuses the known LOG window for pair key constants.
    fuse_widths shares SHR and JUMPI between two address words in
    local ABI gates. compact_indexed emits a short unlimited mask and
    compares LOG3 and ordinary getter sharing, including jump costs.
    guard_args considers retaining arguments from positive entry checks.
    price_headers includes the method prologue when optimizing peak dispatch gas.
    early_topic additionally lets grants bypass a SWAP2 before a shared LOG3.
    stack_windows shortens local address checks and event paths without increasing deployment.
    sized_entry folds redundant short-input guards into checked nonempty tuple headers.
    packed_entry compares relative tables of unique selector residues on local entry.
    size_keys uses MSIZE to form offsets, lengths and tags for pair hashes.
    skip_unlimited branches around the allowance write for indexed
    subFinite moves. It never changes a plain checked subtraction.
    invert_max uses NOT for the zero test in compact and branching debits.
    early_allowance checks the requested word before masking an unlimited debit.
    reuse_amount keeps the event amount live for the carry check on local moves.
    sink_static allows local moves to share an exceptional static barrier on rejection.
    With no method weights and a zero baseline budget it also compares
    expected worst losses for the first cold transaction. Explicit
    deployment-only builds leave sink_static disabled.
    late_windows=False pins the eager memory schedule for cost comparisons.
    Verification always considers both schedules using the submitted bytes.
    Hot pair lookups can fold the hash mask to a PUSH21 literal.
    compact_pairs reuses LOG lengths and prices an SLOAD/RETURN
    at the end of a paired read, shared with ordinary getters.
    place_getters also considers fallthrough after the hottest ordinary
    getter when a pair lookup shares its load and reply.
    share_payments compares a common acknowledgement across argument sizes
    with one helper for each size, taking account of call frequencies.
    share_reads compares identical runs of strict external reads, with
    direct return forwarding or a shared checked arithmetic continuation.
    retire_formula eliminates copies on the last use of intermediate
    values in the shared arithmetic, leaving the return PC intact.
    borrow_targets reuses live addresses in the shared STATICCALL window.
    place_methods compares jump-delimited block placements, including
    post-call fallthrough, and permits deeper indexed chains on skewed
    call mixes. Replay only needs match_code.
    compact_sequences shortens guarded arithmetic on mixed calls and
    reuses compact_debits for local moves in the same contract. Both
    the early exit and the successful subtraction are lifted from bytes.
    minimax_dispatch minimizes the worst selector path first, then the
    usual forecast cost among eligible layouts with that same maximum.
    """
    if type(stack_windows) is not bool or (stack_windows and (
            (guarded and not isinstance(getters, fixed.PairGetters)) or match_code is not None)):
        raise ValueError("stack_windows requires direct-entry or a guarded pair client build")
    if type(packed_entry) is not bool or (packed_entry and (guarded or match_code is not None)):
        raise ValueError("packed_entry is a direct-entry build hint")
    if allowance_mix is not None and (match_code is not None or skip_unlimited or
                                       not (compact_debits and compact_indexed and invert_max)):
        raise ValueError("allowance_mix requires a compact automatic build")
    if type(reuse_amount) is not bool or (reuse_amount and match_code is not None):
        raise ValueError("reuse_amount is a boolean build hint")
    if type(sink_static) is not bool or (sink_static and match_code is not None):
        raise ValueError("sink_static is a boolean build hint")
    if type(late_windows) is not bool or (not late_windows and match_code is not None):
        raise ValueError("late_windows is a boolean build hint")
    if type(early_allowance) is not bool or (early_allowance and match_code is not None):
        raise ValueError("early_allowance is a boolean build hint")
    if type(invert_max) is not bool or (invert_max and match_code is not None):
        raise ValueError("invert_max is a boolean build hint")
    if type(skip_unlimited) is not bool or (skip_unlimited and match_code is not None):
        raise ValueError("skip_unlimited is a boolean build hint")
    if type(size_keys) is not bool or (size_keys and match_code is not None):
        raise ValueError("size_keys is a boolean build hint")
    if type(guard_args) is not bool:
        raise ValueError("guard_args must be boolean")
    if guard_args and match_code is not None:
        raise ValueError("guard_args is a build hint")
    if type(sized_entry) is not bool:
        raise ValueError("sized_entry must be boolean")
    if sized_entry and match_code is not None:
        raise ValueError("sized_entry is a build hint")
    if type(price_headers) is not bool:
        raise ValueError("price_headers must be boolean")
    if price_headers and match_code is not None:
        raise ValueError("price_headers is a build hint")
    if type(early_topic) is not bool:
        raise ValueError("early_topic must be boolean")
    if early_topic and match_code is not None:
        raise ValueError("early_topic is a build hint")
    if early_topic and not compact_indexed:
        raise ValueError("early_topic requires compact_indexed")
    if type(compact_sequences) is not bool:
        raise ValueError("expected a boolean compact sequences option")
    if compact_sequences and match_code is not None:
        raise ValueError("compact sequences only applies when building")
    if type(minimax_dispatch) is not bool:
        raise ValueError("expected a boolean minimax dispatch option")
    if minimax_dispatch and match_code is not None:
        raise ValueError("minimax dispatch only applies when building")
    if type(borrow_targets) is not bool:
        raise ValueError("expected a boolean borrow targets option")
    if type(place_getters) is not bool:
        raise ValueError("expected a boolean place getters option")
    if type(retire_formula) is not bool:
        raise ValueError("expected a boolean retire formula option")
    if type(share_reads) is not bool:
        raise ValueError("expected a boolean share reads option")
    if type(place_methods) is not bool:
        raise ValueError("expected a boolean method placement option")
    if type(share_payments) is not bool:
        raise ValueError("expected a boolean share payments option")
    if type(compact_pairs) is not bool:
        raise ValueError("expected a boolean compact pairs option")
    if type(compact_indexed) is not bool:
        raise ValueError("expected a boolean compact indexed option")
    if type(fuse_widths) is not bool:
        raise ValueError("expected a boolean fuse widths option")
    if type(compact_debits) is not bool:
        raise ValueError("expected a boolean compact debit option")
    if type(mixed_jumps) is not bool:
        raise ValueError("expected a boolean mixed jumps option")
    if type(guarded) is not bool:
        raise ValueError("expected a boolean entry guard")
    if type(zero_transfer_percent) is not int or not 0 <= zero_transfer_percent <= 100:
        raise ValueError("zero transfer percentage must be an integer from 0 to 100")
    if zero_transfer_percent and expected_calls is None and call_weights is None:
        raise ValueError("--zero-transfer-percent requires --expected-calls or --call-weight")
    if (minimax_dispatch or price_headers or packed_entry) and expected_calls is None and call_weights is None:
        expected_calls = 0
    getters = getters or fixed.Getters(())
    reads = tuple(fixed_remote.Read.parse(r) for r in remotes) if remotes is not None else ()
    calls = tuple(fixed_sends.Send.parse(r) for r in sends) if sends is not None else ()
    if not guarded and (calls or reads):
        raise ValueError("direct entry requires local methods without external calls")
    if not guarded and any(fixed_updates.needs_sequence(r) for r in updates.rows.values()):
        raise ValueError("guarded local sequences require guarded entry")
    methods = _catalogue(updates, getters, methods, order, reads, calls)
    if match_code is not None:
        packed_entry = not guarded and fixed_packed.prefix(match_code) is not None
        widths = fixed_dispatch.linear_widths(match_code, len(methods), guarded=guarded)
        mixed_jumps = len(set(widths)) > 1
    # A different number of stack temporaries can change the prefix plan,
    # cached slots and layout choices. Search the original plans on replay.
    optimized = calls
    if _math_replay(calls):
        optimized = tuple(map(fixed_rounding.compact, calls))
    batches = [optimized]
    if match_code is not None and optimized != calls:
        batches.append(calls)
    # A byte signature is only a replay hint. Recompilation must still
    # match the complete image, even if the sequence occurs in a literal.
    modes = (fuse_widths,)
    windows = ((compact_pairs, size_keys),)
    if match_code is not None:
        modes = (True, False) if b"\x17\x60\xa0\x1c\x60" in match_code else (False,)
        has_window = any(bytes([0x20, dup, 0x60, 156, 0x1b, 0x17]) in match_code for dup in (0x82, 0x83, 0x84))
        windows = [(False, False)]
        if has_window:
            windows.insert(0, (True, False))
        if b"\x59\x52\x59\x5f\x20" in match_code or fixed_stack.hint(match_code):
            windows.insert(0, (False, True))
    for batch, fuse, (reuse_window, size_keys) in product(batches, modes, windows):
        out = _layout(updates, getters, methods, reads, batch, expected_calls, match_code,
                      creation_plan, call_weights, batch != calls, zero_transfer_percent,
                      guarded, mixed_jumps, compact_debits, fuse, compact_indexed, share_payments,
                      reuse_window, place_methods, share_reads, retire_formula, place_getters, borrow_targets,
                      minimax_dispatch, compact_sequences, early_topic, price_headers, guard_args, size_keys,
                      packed_entry, stack_windows, sized_entry, skip_unlimited, invert_max,
                      allowance_mix, early_allowance, late_windows, sink_static, reuse_amount)
        if out:
            return out
    raise ValueError("runtime.hex differs from local compilation")


def _layout(updates, getters, methods, reads, calls, expected_calls, match_code,
            creation_plan, call_weights, round_up, zero_transfer_percent, guarded, mixed_jumps,
            compact_debits, fuse_widths, compact_indexed, share_payments, compact_pairs, place_methods, share_reads,
            retire_formula, place_getters, borrow_targets, minimax_dispatch, compact_sequences, early_topic, price_headers,
            guard_args, size_keys, packed_entry, stack_windows, sized_entry, skip_unlimited, invert_max,
            allowance_mix, early_allowance, late_windows, sink_static, reuse_amount):

    fold = any(tag % 256 == 0 and count for tag, count, _ in methods.values())
    typed = {name for name, row in updates.rows.items() if fixed_updates.needs_sequence(row)}
    guarded_pairs = {name for name, row in updates.rows.items() if "pairBase" in row and row.get("errors")}
    sources = {}
    replay_stack = (match_code is not None and (not guarded or isinstance(getters, fixed.PairGetters))
                    and fixed_stack.hint(match_code))
    hint = None if packed_entry else _body_hint(match_code, methods, guarded)
    prices = fixed_dispatch.Pricing(methods, creation_plan, call_weights)
    moduli = ()
    if packed_entry and match_code is None:
        moduli = tuple(fixed_packed.divisors(methods, prices.weights))

    def candidate(lock_local, *, costs=None, windows=False, sink=False, jump_nonzero=False, compact_credit=None,
                  attach=False, updates=updates, reuse=True, inline=False,
                  compact=True, inline_calls=False,
                  inline_mixed_reads=False, share_mixed=True, scale=False, simplify_div=False,
                  live_targets=False, last_use=False, stage=False, batch=False, exit_owner=None, getter_layout=None, getter_owner=None,
                  join_reads=False, reuse_args=True, prefixes=(), join_calls=None, mixed_slots=False, read_helpers=None,
                  reuse_checks=False, cache_books=False, pair_effects=False, cache_args=False,
                  retain_indexed=False, joins=None, direct=(), compact_debits=False, defer_pairs=False, quotient=None,
                  literals=(), compact_sequences=False, retain_guards=False, reverse_joint=False, skip_unlimited=False, invert_max=False):
        guard_costs = {} if retain_guards else None
        if sink:
            # Only locally certified joint moves with a guaranteed LOG on
            # the no-write path. Keep all precondition and ABI exits intact.
            moves = {name for name, plan in (joins or {}).items() if plan.joint and plan.late_window}
            # Plain checked debits never emit an unlimited mask. The
            # original build hint cannot be recovered on those paths.
            masked = any(test[0] == "subFinite" for n in moves for test in updates.rows[n]["tests"])
            if (not moves or guarded or reads or calls or typed or lock_local or skip_unlimited
                    or not compact_debits or (masked and quotient is not fixed_updates.Quotient.CHECK_FIRST)
                    or any(updates.rows[n].get("before") or "probe" in updates.rows[n] for n in moves)):
                return None
            joins = {n: replace(plan, sink_probe=True) if n in moves else plan for n, plan in joins.items()}
            if jump_nonzero:
                for name in moves:
                    if fixed_updates.can_jump_nonzero(updates.rows[name], joins[name]):
                        joins[name] = replace(joins[name], jump_nonzero=True)
            direct = moves.union(direct)
        if compact_credit and retain_indexed and not (guarded or reads or calls or typed):
            joins = dict(joins or {})
            for name, row in updates.rows.items():
                if fixed_updates.move_amount_offset(row) is None:
                    continue
                move = joins.get(name, fixed_updates.MoveLayout())
                if compact_credit == "joint" and not move.joint:
                    continue
                joins[name] = replace(move, reuse_amount=True)
                if costs is not None:
                    skipped = zero_transfer_percent if move.zero or move.empty_exit else 0
                    costs[name] = costs.get(name, 0) + fixed_updates.credit_savings(skipped)
        image, names = _body(updates, getters, methods, reads, calls, lock_local=lock_local,
                             reuse=reuse, inline_reads=inline, compact=compact, inline_calls=inline_calls,
                             inline_mixed_reads=inline_mixed_reads, share_mixed=share_mixed and compact,
                             scale=scale, simplify_div=simplify_div,
                             live_targets=live_targets, last_use=last_use, stage=stage, batch=batch, exit_owner=exit_owner,
                             getter_layout=getter_layout, getter_owner=getter_owner, join_reads=join_reads,
                             reuse_args=reuse_args,
                             prefixes=prefixes, join_calls=join_calls, mixed_slots=mixed_slots,
                             read_helpers=read_helpers, reuse_checks=reuse_checks,
                             cache_books=cache_books, pair_effects=pair_effects, cache_args=cache_args,
                             retain_indexed=retain_indexed, joins=joins, direct=direct,
                             compact_debits=compact_debits or compact_sequences,
                             fuse_widths=fuse_widths, defer_pairs=defer_pairs, quotient=quotient,
                             compact_sequences=compact_sequences, guard_costs=guard_costs, size_keys=size_keys,
                             skip_unlimited=skip_unlimited, invert_max=invert_max)
        if guard_costs and costs is not None:
            for name, saved in guard_costs.items():
                costs[name] = costs.get(name, 0) + saved

        if literals or compact_pairs or size_keys:
            _fold_pair_keys(image, names, literals, compact_pairs, size_keys=size_keys, excluded=guarded_pairs)

        if windows:
            image = fixed_stack.schedule(image, names, getters, joins, private_return=not (guarded or sink))
            if image is None:
                return None

        if sink:
            image.emit("debitFailure: DEST 0 0 TSTORE 0 0 REVERT")

        def link(body):
            # Relative tables reorder the arms. Leave order-dependent literal
            # folding on the ordinary route, whose replay decodes physical sites.
            if packed_entry and match_code is not None:
                if literals:
                    return None
                return fixed_packed.link(body, methods, names, fixed_packed.prefix(match_code), match=match_code)
            if reverse_joint and (not packed_entry or literals):
                return None
            original = None if reverse_joint else ordinary(body)
            if moduli and not literals:
                for image in fixed_packed.variants(body, methods, names, moduli):
                    if original is None or fixed_dispatch.prefer_direct(
                            original, image, methods, creation_plan, expected_calls, call_weights, {},
                            minimax=minimax_dispatch, price_headers=price_headers):
                        original = image
            return original

        def ordinary(body):
            def route(source):
                if fold and match_code is not None:
                    recovered = fixed_sized.recover(match_code, source, methods, names, guarded, _assemble)
                    if recovered is not None:
                        return recovered
                if hint is not None:
                    stub, miss = hint
                    if not source.could_match(match_code, len(stub)):
                        return None
                    data, _, _ = bucket.fixed_layout(source, methods, stub, names, reject_pc=miss)
                    if len(data) != len(match_code) or data[len(stub):] != match_code[len(stub):]:
                        return None
                result = _link(source, methods, names, expected_calls, match_code, creation_plan,
                               call_weights, guarded, mixed_jumps, place_methods, minimax_dispatch, price_headers,
                               prices=prices)
                if sized_entry and fold and result[3] == "absolute":
                    sources[result[0]] = source, names
                return result

            if not place_methods and match_code is None:
                return route(body)
            try:
                original = route(body)
            except fixed_dispatch.RuntimeTooLarge:
                # A relocated image may fit where the original did not.
                moved = fixed_placement.propose(body, names, guarded=guarded)
                if moved is None:
                    raise
                return route(moved)
            if match_code is not None and original is not None and original[0] == match_code:
                return original
            moved = fixed_placement.propose(body, names, guarded=guarded)
            if moved is None:
                return original
            try:
                placed = route(moved)
            except fixed_dispatch.RuntimeTooLarge:
                return original
            if match_code is not None:
                return placed
            if fixed_dispatch.prefer_direct(original, placed, methods, creation_plan,
                                            expected_calls, call_weights, {}, minimax=minimax_dispatch, price_headers=price_headers):
                return placed
            return original

        # A continuation is a normal part of each independently lifted trace.
        # Compare total gas, including method-specific adapter jumps.
        if costs is None or inline_calls or len(calls) < 2:
            return link(image)
        groups = fixed_sends._groups(calls, share_mixed=share_mixed and compact)
        merged = fixed_continuations.merge(image, groups)
        try_reads = read_helpers and (share_reads or match_code is not None)
        if not try_reads and merged is None:
            return link(image)
        variants = [(image, {})]
        if merged is not None:
            if merged[1] and (attach or match_code is not None):
                attached = fixed_continuations.merge(image, groups, fallthrough=True)
                if attached is not None:
                    variants.append(attached)
            variants.append(merged)
        best, best_costs = None, {}
        for base, baseline in variants:
            options = [(base, {})]
            if try_reads:
                options.extend(fixed_read_runs.alternatives(
                    base, groups, names, call_weights, all_owners=attach or match_code is not None,
                    borrowed=any(w.borrowed for w in read_helpers.values())))
            for body, extra in options:
                try:
                    linked = link(body)
                except fixed_dispatch.RuntimeTooLarge:
                    continue
                if match_code is not None:
                    if linked is not None and linked[0] == match_code:
                        return linked
                    continue
                delta = {k: baseline.get(k, 0) + extra.get(k, 0) for k in baseline.keys() | extra.keys()}
                if attach and linked[0] in sources:
                    # A different fallthrough can change which jumps fit in
                    # PUSH1 after the ABI guards shrink. Price the final
                    # headers, including any shared scalar return, on both sides.
                    source, labels = sources[linked[0]]
                    linked = fixed_sized.improve(linked, source, methods, labels, guarded, _assemble,
                                                 creation_plan, call_weights, savings=delta)
                gains = {k: delta.get(k, 0) - best_costs.get(k, 0) for k in best_costs.keys() | delta.keys()}
                if best is None or fixed_dispatch.prefer_direct(
                        best, linked, methods, creation_plan, expected_calls, call_weights, gains,
                        minimax=minimax_dispatch, price_headers=price_headers):
                    best, best_costs = linked, delta
        for name, delta in best_costs.items():
            costs[name] = costs.get(name, 0) + delta
        return best

    # Compare only pure query groups. Stateful requests have continuations
    # with SSTORE and lock release, whose costs differ from a word return.
    plain = [r for r in reads if r.result is None]
    compare = (fixed_dispatch.supported(len(methods)) and len(plain) > 1
               and all(r.output is None for r in plain))
    layouts = [({}, {})]
    if compare:
        # No return label or call to the helper (15 gas), one strict
        # guard and return in place (32 gas). With no argument words
        # MSIZE also replaces three PUSH1 instructions.
        savings = {r.name: 47 if r.args else 50 for r in plain}
        # Local getters also lose the shared 32-byte reply. A private
        # exit saves the round trip (12) plus one PUSH1 to MSIZE (1).
        ordinary = getters.ordinary
        savings.update(dict.fromkeys(ordinary.names, 13 if len(ordinary.names) <= 3 else 1))
        layouts.append((dict(inline=True), savings))
    profiled = expected_calls is not None or call_weights is not None or match_code is not None
    if fixed_dispatch.supported(len(methods)) and (savings := fixed_remote.join_savings(reads)):
        layouts += [(opts | dict(join_reads=True), gains | savings) for opts, gains in layouts]
    # Multi-key reads hash through scratch memory and use a different
    # return convention. Only the ordinary scalar/indexed emitter is safe.
    ordinary = getters.ordinary
    pair_load = isinstance(getters, fixed.PairGetters) and (compact_indexed or match_code is not None)
    if not reads and not calls and (type(getters) is fixed.Getters or pair_load) and len(ordinary.names) >= 2:
        # A shared SLOAD replaces each private SLOAD and folds the return
        # helper into the first physical arm. Compared with a shared reply
        # this saves PUSH + JUMP (11) there. Compared with private returns
        # it costs DEST (1) there and PUSH + JUMP + DEST (12) elsewhere.
        shared = len(ordinary.names) > 3
        compare_exits = profiled and fixed_dispatch.supported(len(methods))
        if shared or compare_exits:
            savings = dict.fromkeys(ordinary.names, 0 if shared else -12)
            savings[ordinary.first] += 11
            layout = (dict(getter_layout="shared_load"), savings)
            if shared and match_code is not None:
                layouts.insert(0, layout)
            else:
                layouts.append(layout)
            if shared and compare_exits:
                layouts.append((dict(getter_layout="inline"), dict.fromkeys(ordinary.names, 12)))
    if (not calls and not reads and isinstance(getters, fixed.PairGetters)
            and getters.pairs and ordinary.names
            and (compact_pairs if match_code is None else bytes.fromhex("5b545f5260205ff3") in match_code)):
        # A fallthrough DEST costs 1 gas on the paired read. Standalone
        # scalar/indexed reads replace MSIZE with PUSH1 32 (+1), and pay
        # PUSH + JUMP + DEST (+12) if they had private returns.
        penalty = 1 if len(ordinary.names) > 3 else 13
        gains = dict.fromkeys(ordinary.names, -penalty) | {getters.pairs[0]: -1}
        layouts.append((dict(getter_layout="pair_load"), gains))
        if len(ordinary.scalars) < len(ordinary.names):
            layouts.append((dict(getter_layout="pair_load_late_index"), gains))
        # Move the fallthrough edge, charging the exact PUSH + JUMP (11)
        # to the old owner and crediting the new owner. During replay we
        # need no profile: re-enumerate ordinary entries and match the bytes.
        owners = ()
        if match_code is not None:
            owners = ordinary.names
        elif place_getters and call_weights is not None:
            weights = fixed_dispatch.profile(methods, call_weights)

            def count(name):
                return weights[methods[name][0]]

            hot = max(ordinary.names, key=count)
            if count(hot) > count(getters.pairs[0]):
                owners = (hot,)
        for owner in owners:
            costs = gains | {owner: gains[owner] + 11, getters.pairs[0]: -12}
            layouts.append((dict(getter_layout="pair_load", getter_owner=owner), costs))
    if calls and fixed_dispatch.supported(len(methods)):
        if any(c.reads for c in calls):
            # Compare strict reads and payments independently.
            savings = fixed_sends.inline_read_savings(calls)
            layouts += [(opts | dict(inline_mixed_reads=True), gains | savings) for opts, gains in layouts]
            prefixes, delta = fixed_prefix.discover(reads, calls)
            if prefixes:
                common = []
                for opts, gains in layouts:
                    if opts.get("join_reads") and opts.get("inline_mixed_reads"):
                        costs = {k: gains.get(k, 0) + delta.get(k, 0) for k in gains.keys() | delta.keys()}
                        common.append((opts | dict(prefixes=prefixes), costs))
                if _math_replay(calls):
                    plain = common.copy()
                    for retire in ((True, False) if match_code is not None else (retire_formula,)):
                        shared, savings = fixed_formula.discover(prefixes, reads, calls, retire=retire)
                        if savings and (match_code is None or not retire or
                                        any(p.formula and p.formula.retired for p in shared)):
                            common += [(opts | dict(prefixes=shared), gains | {
                                name: gains.get(name, 0) + amount for name, amount in savings.items()})
                                for opts, gains in plain]
                layouts = common + layouts
            queries = list(fixed_remote.groups(reads))
            # Replay only tries the additional layout when the borrowed
            # STATICCALL signature occurs. All bytes must still match.
            borrow = borrow_targets if match_code is None else bytes.fromhex("60205f6024601c855afa") in match_code
            for opts, gains in layouts.copy():
                if not opts.get("inline_mixed_reads"):
                    continue
                pairs = opts.get("prefixes", ())
                for forward in ((True, False) if pairs else (False,)):
                    windows, penalties = fixed_sends.read_windows(calls, pairs, queries, forward=forward)
                    if not windows:
                        continue
                    layouts.append((opts | dict(read_helpers=windows), gains | {
                        name: gains.get(name, 0) + amount for name, amount in penalties.items()}))
                    if not borrow:
                        continue
                    compact = tuple(fixed_formula.borrow(pairs, reads, calls, windows)) if pairs else ()
                    windows, penalties = fixed_sends.read_windows(
                        calls, compact, queries, forward=forward, borrowed=True)
                    layouts.append((opts | dict(read_helpers=windows, prefixes=compact), gains | {
                        name: gains.get(name, 0) + amount for name, amount in penalties.items()}))
            original = fixed_sends.call_windows(calls)
            if original[0]:
                moved = fixed_sends.call_windows(calls, relocate=True)
                options = [moved, original] if moved != original else [original]
                # Reconstruct the common width from a local search. A matching
                # byte sequence is only a hint; the entire image must match.
                if len(original[0]) > 1:
                    if match_code is not None and b"\x5b\x60\x1c\x5f\x60\x20\x94\x5a\xf1" in match_code:
                        options = [({n: fixed_sends.CallWindow(w.tag, w.owner, entry)
                                     for n, w in windows.items()}, costs)
                                   for windows, costs in options for entry in windows] + options
                    elif share_payments:
                        options += [fixed_sends.share_payments(calls, windows, costs, call_weights)
                                    for windows, costs in options]
                if match_code is not None:
                    # Older helpers always left first selectors at the call site.
                    for relocate in (True, False):
                        old = fixed_sends.call_windows(calls, relocate=relocate, share_first=False)
                        if old not in options:
                            options.append(old)
                layouts += [(opts | dict(join_calls=windows), gains | {
                    name: gains.get(name, 0) + amount for name, amount in penalties.items()})
                    for windows, penalties in options for opts, gains in layouts]
        elif profiled:
            savings = fixed_sends.inline_savings(calls)
            if savings:
                layouts += [(opts | dict(inline_calls=True), gains | savings) for opts, gains in layouts]

    # Direct CALLs have no return address. Archive replay also retains
    # the old shared window with a distinct continuation per method.
    exits = fixed_sends.release_options(calls, forecast=profiled and fixed_dispatch.supported(len(methods)))
    if exits:
        joined = [(opts | dict(exit_owner=name), gains | delta)
                  for name, delta in exits for opts, gains in layouts if not opts.get("inline_calls")]
        layouts = joined + [row for row in layouts if match_code is not None or row[0].get("inline_calls")]

    if fixed_sends.repeated(calls):
        # Include the original layout for archived images and for short
        # selectors where caching costs more to deploy than it saves.
        cached = []
        for opts, gains in layouts:
            delta = fixed_sends.batch_savings(calls, inline=opts.get("inline_calls", False))
            cached.append((opts | dict(batch=True), gains | {
                name: gains.get(name, 0) + amount for name, amount in delta.items()}))
        layouts.extend(cached)

    latest = layouts
    if any(c.reads and c.effect for c in calls):
        # Replay the earlier slot caches and the original reloads with
        # their own layouts (including shared view/action prefixes).
        latest = [(dict(opts, mixed_slots=True), gains) for opts, gains in layouts]
        layouts = latest + (layouts if match_code is not None else [])
        # Only arithmetic sequence replay normalizes dynamic MUL checks.
        if _math_replay(calls):
            latest = [(dict(opts, reuse_checks=True), gains) for opts, gains in latest]
            layouts = latest + (layouts if match_code is not None else [])
        if any(c.reads and c.sender_base is not None and c.effect and len(c.effect["writes"]) > 1
               for c in calls):
            # Only apply to the newest layout for each helper combination.
            latest = [(dict(opts, cache_books=True), gains) for opts, gains in latest]
            layouts = latest + (layouts if match_code is not None else [])

    if any(c.sender_base is not None and c.effect and len(c.effect["writes"]) == 2 for c in calls):
        latest = [(dict(opts, pair_effects=True), gains) for opts, gains in latest]
        layouts = latest + (layouts if match_code is not None else [])

    if any(c.reads and c.effect and fixed_sends.retained_arguments(c, 1, calls) for c in calls):
        latest = [(dict(opts, cache_args=True), gains) for opts, gains in latest]
        layouts = latest + (layouts if match_code is not None else [])

    if (guard_args or match_code is not None) and any(
            c.reads and c.effect and fixed_sends.retained_arguments(c, 1, calls, from_checks=True)
            and any(fixed_sends.guarded_arguments(c))
            for c in calls):
        guarded_layouts = [(dict(opts, cache_args=True, retain_guards=True), gains) for opts, gains in latest]
        latest = guarded_layouts + latest
        layouts = guarded_layouts + layouts

    if type(updates) is fixed_updates.Updates and any(map(fixed_updates.indexed_log, updates.rows.values())):
        # Stack reuse shortens both code and execution. A common suffix
        # trades one jump against fewer bytes, so price both linked images.
        debit_modes = (compact_debits,)
        if match_code is not None and any(fixed_updates.indexed_log(row) and
                                          (row["tests"] or "senderBase" in row) for row in updates.rows.values()):
            debit_modes = (True, False)
        masks = fixed_updates.Quotient
        quotient = masks.MASK_FIRST if compact_indexed else None
        if early_allowance and compact_debits and compact_indexed and invert_max:
            quotient = masks.CHECK_FIRST
        guards = [(quotient, skip_unlimited, invert_max)]
        if allowance_mix:
            # Compare both with the same base penalties. Account for
            # MAX, zero exits and joint destinations once per final layout.
            guards.append((None, True, invert_max))
        if match_code is not None:
            # A hit inside a literal is just a hint. Always try the original
            # shift mask too, then require exact reproduction of the image.
            guards = []
            if bytes.fromhex("8054828110") in match_code and bytes.fromhex("5780195f108304") in match_code:
                guards.append((masks.CHECK_FIRST, False, True))
            for inv, prefix in ((True, b"\x80\x54\x80\x19"), (False, b"\x80\x54\x80\x60\x01\x01")):
                if prefix + b"\x5f\x10\x83\x04" in match_code:
                    guards.append((masks.MASK_FIRST, False, inv))
                if prefix in match_code and b"\x57\x50\x50" in match_code:
                    guards.append((None, True, inv))
            guards.append((None, False, False))
        kept = [(dict(opts, retain_indexed=True, compact_debits=flag, quotient=mask,
                      skip_unlimited=skip, invert_max=inv), gains)
                for flag, (mask, skip, inv) in product(debit_modes, guards)
                if flag or mask is not masks.CHECK_FIRST for opts, gains in latest]
        joins, penalties = fixed_updates.joint_moves(
            updates.rows, size_keys=size_keys, skip_unlimited=skip_unlimited)
        joint = [(dict(opts, joins=joins), gains | penalties) for opts, gains in kept] if joins else []
        if packed_entry and joins:
            # A byte per destination limits how far the last entry can be.
            # Let the larger debit arm own the shared tail as an alternative.
            reverse, costs = fixed_updates.joint_moves(
                updates.rows, size_keys=size_keys, delegated_first=True, skip_unlimited=skip_unlimited)
            joint += [(dict(opts, joins=reverse, reverse_joint=True), gains | costs) for opts, gains in kept]
        latest = joint + kept
        # Compare shared and private tails with and without a zero path.
        # A replay matches the exact bytes without trusting the forecast.
        if zero_transfer_percent or match_code is not None:
            for opts, gains in tuple(latest):
                moves, delta = fixed_updates.zero_moves(
                    updates.rows, opts.get("joins", {}), zero_transfer_percent, skip_unlimited=skip_unlimited)
                if moves:
                    costs = gains | {name: gains.get(name, 0) + gas for name, gas in delta.items()}
                    latest.append((dict(opts, joins=moves), costs))
                    if (late_windows and size_keys and opts.get("joins") and
                            (match_code is None or bytes.fromhex("599081526020") in match_code)):
                        late, extra = fixed_updates.late_windows(updates.rows, moves, zero_transfer_percent)
                        adjusted = costs | {name: costs[name] + gas for name, gas in extra.items()}
                        latest.append((dict(opts, joins=late), adjusted))
                    if joins and not opts.get("joins") and (compact_indexed or match_code is not None):
                        shared, extra = fixed_updates.shared_zero(moves, joins, zero_transfer_percent)
                        adjusted = costs | {name: costs[name] + gas for name, gas in extra.items()}
                        latest.append((dict(opts, joins=shared), adjusted))
        topics = (False, True) if early_topic else ((False,) if compact_indexed else ())
        if match_code is not None:
            topics = tuple(early for early, prefix in ((True, b"\x91\x5b\xa3"), (False, b"\x5b\x91\xa3"))
                           if prefix in match_code or (early and replay_stack))
        candidates = tuple(latest)
        for early in topics:
            for opts, gains in candidates:
                joint_exit = fixed_updates.joint_replies(updates.rows, opts.get("joins", {}), early_topic=early)
                if joint_exit:
                    moves, delta = joint_exit
                    costs = gains | {name: gains.get(name, 0) + gas for name, gas in delta.items()}
                    latest.append((dict(opts, joins=moves), costs))
                    if pair_load and not opts.get("getter_layout", "").startswith("pair_load"):
                        latest.append((dict(opts, joins=moves, defer_pairs=True), costs))
        if match_code is not None and topics:
            # A shared LOG3 marker strongly suggests a shared reply. Check
            # those candidates first, including both allowance paths, before
            # enumerating unrelated remote call layouts. Keep all fallbacks
            # in case the marker occurs inside a literal.
            latest = latest[len(candidates):] + list(candidates)
        layouts = latest + (layouts if match_code is not None else [])

    if type(updates) is fixed_updates.Updates:
        # A plain assignment, including a pair grant, faults in static mode
        # at SSTORE. Sender transfers have an implicit checked debit first.
        # Keep the previous layout for archives with an explicit TSTORE.
        direct = frozenset(name for name, row in updates.rows.items()
                           if row["writes"] and not row["tests"] and not row.get("before")
                           and "senderBase" not in row)
        if direct:
            # The entry guard is independent of the body scheduler. Match
            # older unshared bodies even when their assignments start directly.
            layouts = ([(dict(opts, direct=direct), gains) for opts, gains in layouts]
                       + (layouts if match_code is not None else []))

    if profiled and (compact_indexed or match_code is not None) and fixed_dispatch.supported(len(methods)):
        literals = _literal_keys(methods, updates, getters, expected_calls, call_weights,
                                 match_code, zero_transfer_percent, size_keys=size_keys)
        if literals:
            if match_code is not None:
                layouts = [(dict(opts, literals=literals), gains) for opts, gains in layouts]
            else:
                layouts += [(dict(opts, literals=literals), gains | {
                    name: gains.get(name, 0) + gas for name, gas in literals.items()})
                    for opts, gains in layouts]

    # Compare whole linked candidates, including PUSH widths and router
    # changes. Savings are relative to the same pair of shared helpers.
    linked, best = None, {}
    # For archived images, undo mixed-call optimizations in reverse order.
    # The first two releases also changed ordinary CALLs.
    features = ("scale", "simplify_div", "live_targets", "last_use")
    variants = [dict.fromkeys(features, True)]
    if match_code is not None and calls:
        count = len(features) if any(c.reads for c in calls) else 2
        variants.extend(dict.fromkeys(features[:n], True) for n in reversed(range(count)))
    if updates.supports_staging and any(
            fixed_updates.staged_event(row, "@reject JUMPI")
            for row in updates.rows.values() if "pairBase" not in row and not fixed_updates.needs_sequence(row)):
        # Archive replay can also select pre-staging layouts.
        variants = [variants[0] | dict(stage=True)] + (variants if match_code is not None else [])
    if type(updates) is fixed_updates.Updates:
        # Only ordinary local actions have flat, immutable source keys.
        # Preserve the preceding plan for exact archived image replay.
        stage = variants[0].get("stage", False)
        plans = {name: parts for name, row in updates.rows.items()
                 if "pairBase" not in row and name not in typed and
                 (parts := fixed_updates.retained_reads(row, "@reject JUMPI", stage=stage))}
        if plans:
            cached = fixed_updates.Updates(updates.rows.values(), plans=plans)
            variants = [dict(variants[0], updates=cached)] + (variants if match_code is not None else [])
        if typed and match_code is not None:
            # Reproduce both earlier schedules with repeated reads.
            variants += [dict(v, updates=fixed_updates.Updates(
                updates.rows.values(), plans=v.get("updates", updates).plans,
                reuse_bounds=checked, cache_typed=False))
                for checked in (True, False) for v in variants]
    if match_code is not None and any(r.following for r in reads):
        # Older computed views rewrote every argument after a STATICCALL.
        variants += [dict(v, reuse_args=False) for v in variants]
    # Each replacement removes operations on both edges. Replay also
    # searches the original emitter, without a forecast or flags.
    full = variants[0]
    if ((compact_sequences or match_code is not None) and _math_replay(calls)
            and any(c.reads and (c.effect or any(s.before for s in c.following)) for c in calls)):
        short = dict(full, compact_sequences=True)
        if match_code is None:
            variants = [short]
        else:
            # A legacy SUB! sequence is a scheduling hint only. Keep both
            # options even when these bytes appear as data in PUSH literals.
            legacy = b"\x80\x91\x90\x03\x80\x91\x10" in match_code
            variants.insert(int(legacy), short)
    if replay_stack:
        variants = [dict(v, windows=True) for v in variants] + variants
    if replay_stack and bytes.fromhex("5b5f5f5d5f5ffd") in match_code:
        # A hint in a literal cannot prevent replay of any earlier schedule.
        variants = [dict(v, sink=True, jump_nonzero=jump)
                    for jump in (True, False) for v in variants if v.get("windows")] + variants
    if match_code is not None and bytes.fromhex("80548201828110") in match_code:
        # The compact credit has a mandatory literal-free prefix. An
        # unrelated PUSH can contain the bytes, so keep legacy options.
        modes = ["all"]
        # Older builds shortened joint tails only. This can differ from
        # both current and unshortened layouts if another move is private.
        if sum(fixed_updates.move_amount_offset(r) is not None for r in updates.rows.values()) > 2:
            modes.append("joint")
        variants = [dict(v, compact_credit=m) for m, v in product(modes, variants)] + variants
    elif reuse_amount:
        variants = [dict(v, compact_credit="all") for v in variants]
    selected = None
    for options, (layout, gains) in product(variants, layouts):
        if layout.get("prefixes") and options != full and not options.get("compact_sequences") and not (
                guarded and options == dict(full, windows=True)):
            continue
        try:
            gains = gains.copy()
            choice = candidate(False, costs=gains, **layout, **options)
        except (fixed_dispatch.RuntimeTooLarge, fixed_sends.InlineTooDeep):
            continue
        if choice is None:
            continue
        if match_code is not None:
            if choice[0] == match_code:
                linked = choice
                break
            continue
        if allowance_mix and layout.get("skip_unlimited"):
            for name, mix in allowance_mix.items():
                move = layout.get("joins", {}).get(name, fixed_updates.MoveLayout())
                gains[name] = gains.get(name, 0) + mix.savings(move)
        difference = {name: gains.get(name, 0) - best.get(name, 0) for name in gains.keys() | best.keys()}
        if linked is None or fixed_dispatch.prefer_direct(
                linked, choice, methods, creation_plan, expected_calls, call_weights, difference,
                minimax=minimax_dispatch, price_headers=price_headers):
            linked, best, selected = choice, gains, options | layout
    attach = place_methods and selected is not None and (
            sum(bool(c.writes or c.effect) for c in calls) >= 2 or
            bool(share_reads and selected.get("read_helpers")))
    if attach:
        # Reprice every shared read entry with and without adapter fallthrough.
        # Moving a run to the busiest site can widen jumps or prevent a shorter
        # header. Limit this search to the winner of the main layout sweep.
        linked = candidate(False, costs={}, attach=True, **selected)
    if stack_windows and selected is not None:
        # Spend the saved bytes on faster exits only within the selected
        # deployment budget. Keep the router, selector order and all guards.
        try:
            faster = candidate(False, windows=True, attach=attach, costs={}, **selected)
        except fixed_dispatch.RuntimeTooLarge:
            faster = None
        if (faster and faster[1] == linked[1] and faster[3:] == linked[3:]
                and fixed_dispatch.deployment(faster[0], creation_plan)
                <= fixed_dispatch.deployment(linked[0], creation_plan)):
            linked = faster
        if sink_static and expected_calls == 0 and call_weights is None and late_windows and size_keys:
            # With no history the earlier search minimized deployment.
            # Compare a single cold start against that exact baseline.
            trial = fixed_updates.cold_moves(updates.rows, selected.get("joins", {}),
                                             reuse_amount=bool(selected.get("compact_credit")))
            if trial:
                joins, savings = trial
                try:
                    moved = candidate(False, windows=True, sink=True, jump_nonzero=True, attach=attach, costs={},
                                      **(selected | {"joins": joins}))
                except fixed_dispatch.RuntimeTooLarge:
                    moved = None
                if moved and fixed_dispatch.prefer_cold(linked, moved, creation_plan, savings):
                    linked = moved
        elif sink_static:
            # Successful moves save PUSH0 PUSH0 TSTORE. Budget at most
            # one extra jump plus destination per shared boolean reply.
            # A frequent zero amount can pay back the extra ISZERO byte.
            # Reprice each orientation after linking, including PUSH widths.
            flips = {n for n, move in selected.get("joins", {}).items()
                     if fixed_updates.can_jump_nonzero(updates.rows[n], move)}
            original, best = linked, {}
            for jump in ((True, False) if flips else (False,)):
                try:
                    moved = candidate(False, windows=True, sink=True, jump_nonzero=jump,
                                      attach=attach, costs={}, **selected)
                except fixed_dispatch.RuntimeTooLarge:
                    continue
                if (not moved or moved[1] != original[1] or moved[3:] != original[3:]
                        or fixed_dispatch.deployment(moved[0], creation_plan)
                        > fixed_dispatch.deployment(original[0], creation_plan)):
                    continue
                savings = {n: 103 if m.joint and m.late_window else -12
                           for n, m in selected["joins"].items() if m.reply or m.joint and m.late_window}
                if jump:
                    for name in flips:
                        savings[name] += fixed_updates.jump_savings(zero_transfer_percent)
                difference = {name: gas - best.get(name, 0) for name, gas in savings.items()}
                if fixed_dispatch.prefer_direct(linked, moved, methods, creation_plan,
                                                expected_calls, call_weights, difference,
                                                minimax=minimax_dispatch, price_headers=price_headers):
                    linked, best = moved, savings
    if linked is None and match_code is None:
        raise fixed_dispatch.RuntimeTooLarge("invalid runtime size")
    if match_code is not None and linked is None and sum(bool(c.reads) for c in calls) >= 2:
        # Older mixed batches inlined each method separately.
        linked = candidate(False, share_mixed=False)
        if compare and (linked is None or linked[0] != match_code):
            linked = candidate(False, inline=True, share_mixed=False)
    if match_code is not None and (calls or reads) and (linked is None or linked[0] != match_code):
        # Older packages used explicit byte offsets even for fresh words.
        linked = candidate(False, compact=False)
        if compare and (linked is None or linked[0] != match_code):
            linked = candidate(False, inline=True, compact=False)
    if match_code is not None and calls and (linked is None or linked[0] != match_code):
        # Regenerate earlier strict CALL packages before stack reuse.
        linked = candidate(False, reuse=False, compact=False)
    if guarded and match_code is not None and updates.rows and (linked is None or linked[0] != match_code):
        # Earlier packages acquired the lock even for local actions. Replay
        # the whole previous layout, including shared releases and jump widths.
        linked = candidate(True, reuse=False, compact=False)
    if linked is None or (match_code is not None and linked[0] != match_code):
        return None
    if sized_entry and linked[0] in sources:
        body, names = sources[linked[0]]
        linked = fixed_sized.improve(linked, body, methods, names, guarded, _assemble, creation_plan, call_weights)
    code, mode, arms, encoding, dispatch_tags = linked
    indices = tuple(i for i, name in enumerate(methods) if name in updates.rows and name not in typed)
    remote_names = {r.name for r in reads}
    remote_indices = tuple(i for i, name in enumerate(methods) if name in remote_names)
    # State values consumed by arithmetic and event payloads need
    # canonical word bounds beyond simple correspondence with storage.
    bounded = any("senderBase" in r or "pairBase" in r or "moveBase" in r or
                  any(t[0] in fixed_updates.ARITHMETIC for t in r["tests"]) or
                  any(x[0] == "slot" for err in r.get("errors", {}).values() for x in err["args"]) or
                  any(x[0] == "slot" for log in r["logs"] for _, x in log["args"])
                  for r in updates.rows.values())
    send_names = {r.name for r in calls} | typed
    send_indices = tuple(i for i, name in enumerate(methods) if name in send_names)
    return Runtime(code, mode, arms, indices, bounded, remote_indices, encoding, send_indices, dispatch_tags, round_up, guarded)


def infer(module, methods, storage, *, indices=None):
    """Infer local actions from named repository declarations, optionally a subset."""
    fixed.validate_names(module, methods, storage)
    selection = ""
    if indices is not None:
        indices = list(indices)
        if any(type(i) is not int or i < 0 for i in indices):
            raise ValueError("expected nonnegative action indices")
        selection = f" selecting {indices}"
    fixed._lake("build", module, "Hence.IR.Auto.InferUpdates", "Hence.EVM.Keccak")
    source = (f"import {module}\n" + fixed_updates.DRIVER.read_text() +
              f"\n#eval {fixed_updates.EXPORT} (infer_updates {methods}{selection} using {storage})\n")
    return fixed_updates.Updates(json.loads(fixed._lake("env", "lean", "--stdin", source=source)))


def checked(module, methods, storage, events, *, namespace="InstalledUpdates"):
    """Compile an update-only module. Return (Runtime, Lean source) after kernel checking."""
    fixed.validate_names(module, methods, storage, events, namespace)
    updates = infer(module, methods, storage)
    runtime = compile_runtime(updates)
    fixed._lake("build", "Hence.IR.Auto.UpdateReplay")
    source = f"import {module}\nimport Hence.IR.Auto.UpdateReplay\n"
    source += runtime.certificate(methods=methods, storage=storage, events=events, namespace=namespace)
    fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)
    return runtime, source
