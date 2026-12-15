"""Build mixed Fixed runtimes and certify the local action subset.

The generated certificate starts with the linked bytes. Selectors, widths,
slots, guards, assignments and event arguments are rechecked against the public
Lean definitions. A mixed runtime exposes the action subset to the caller and
leaves getters and external queries for separate proofs.
"""
from dataclasses import dataclass
import json
from . import bucket, fixed, fixed_remote, fixed_updates, generate, lift


@dataclass(frozen=True)
class Runtime:
    code: bytes
    mode: str | int
    arms: tuple  # (selector, entry PC, body PC, calldata width) in DSL order
    action_indices: tuple[int, ...]
    bounded: bool = False
    remote_indices: tuple[int, ...] = ()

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
        if self.mode not in bucket.MODES:
            raise ValueError("invalid routing mode")
        mode = f".divisor {self.mode}" if isinstance(self.mode, int) else "." + self.mode
        entries = ", ".join(f"⟨{tag},{pc}⟩" for tag, pc, _, _ in self.arms)
        tags = [tag for tag, _, _, _ in self.arms]
        widths = [width for _, _, _, width in self.arms]
        hints = ",\n  ".join(lift.guarded(self.code, self.body_pc[i], arithmetic=True) for i in self.action_indices)
        pre = f"(Eventful.Ready (Words {storage}) {storage})" if self.bounded else f"(Fits {storage})"
        claim_type = "VerifiedAt " + pre if self.bounded else "Verified"
        if self.action_indices == tuple(range(len(tags))):
            claim = f"""theorem certified : IR.Auto.Update.{claim_type} code table {storage} {events} {methods} :=
  IR.Auto.Update.certify (pre := {pre}) indices traces entry destinations wiring rfl"""
        else:
            claim = f"""theorem selected : (pick {methods} indices).length = indices.length ∧
    ∀ d ∈ pick {methods} indices, WidthGuard.Linked code table
      {pre} (Eventful.Agrees {events} {storage}) d :=
  IR.Auto.Update.certifySelected (pre := {pre}) indices traces entry destinations wiring"""
        return f"""
namespace {namespace}
open FormalEVM IR IR.Auto IR.Auto.FrameProof
set_option maxRecDepth 32000
set_option maxHeartbeats 80000000

def code : EVM.Bytes := {list(self.code)}
def table : Bucket.Plan := {{ mode := {mode}, methods := [{entries}], fallback := none }}
def rows : List FixedEntry.Row := table.methods.zip {widths}
def indices : List Nat := {list(self.action_indices)}
def traces : List WidthGuard.Trace := [
  {hints}]

theorem destinations : EVM.jumpdests code = {generate.jumpdests(self.code)} := by decide +kernel
theorem wiring : {methods}.map (fun d => FixedEntry.tag d.header) = {tags} := by decide +kernel
theorem entry : FixedEntry.Checked code table ({methods}.map DSL.Fixed.Endpoint.header) rows :=
  ⟨by verify_gated_router destinations,rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩

{claim}
    rfl (by verify_guard_paths) (by replay_updates {storage} with {events})

end {namespace}
"""


def _catalogue(updates, getters, methods, order, reads):
    rows = {r["name"]: (r["selector"], len(r["types"]), False)
            for r in updates.rows.values()}
    for r in getters.rows:
        if methods is None or r.name not in methods or r.name in rows:
            raise ValueError(f"expected a unique getter selector for {r.name}")
        rows[r.name] = (methods[r.name][0], int(r.count is not None), True)
    for r in reads:
        if methods is None or r.name not in methods or r.name in rows:
            raise ValueError(f"expected a unique remote selector for {r.name}")
        rows[r.name] = (methods[r.name][0], 0, r.output is None)
    if methods is not None and methods != rows:
        raise ValueError("endpoint plans disagree with the Fixed catalogue")
    names = tuple(order) if order is not None else getters.names + updates.names + tuple(r.name for r in reads)
    if len(names) != len(rows) or set(names) != set(rows):
        raise ValueError("order must list each endpoint exactly once")
    return {name: rows[name] for name in names}


def compile_runtime(updates, *, getters=None, methods=None, order=None, remotes=None):
    """Joint gated router. `methods` is fixed.load(...)[0] for mixed tables.

    `order` is the sequence of names from the source DSL, independent of the
    alphabetically sorted catalogue. The default order is getters, local updates,
    then remote reads. A remote plan has name, target slot, external tag,
    args (self/sender), and output slot (None for views).
    """
    getters = getters or fixed.Getters(())
    reads = tuple(fixed_remote.Read.parse(r) for r in remotes) if remotes is not None else ()
    methods = _catalogue(updates, getters, methods, order, reads)
    tags = [tag for tag, _, _ in methods.values()]
    if not tags or len(set(tags)) != len(tags):
        raise ValueError("expected distinct method selectors in a nonempty table")
    generate.OPS.setdefault("LOG1", 0xa1)
    mode = bucket.choose(tags, False)
    stub = bucket.prefix(dict.fromkeys(tags, 0), None, mode, gate=True)
    image = generate.Image()
    image.emit("0 " * 56 + "reject: " + "0 " * (len(stub)-56))
    if updates.names or any(r.output is not None for r in reads):
        image.emit("done: DEST 0 0 TSTORE STOP")
    if getters.names or any(r.output is None for r in reads):
        image.emit("reply: DEST 0 STORE 32 0 RETURN")
    names = {name: f"arm{i}" for i, name in enumerate(methods)}

    def arm(name, checks=""):
        label = names[name]
        _, n, view = methods[name]
        width = 4 + 32 * n
        if width >= 256:
            raise ValueError("Fixed arm gate expects a one-byte calldata width")
        size = f"{width} SIZE LT OR" if width > 4 else ""
        image.emit(f"{label}: DEST POP VALUE {size} @reject JUMPI {label}.body: {checks}")
        if not view:
            image.emit("1 0 TSTORE")

    getters.emit(arm, image.emit, arg="4 LOAD", reject="@reject JUMPI", reply="@reply JUMP")
    for name in updates.names:
        updates.emit(name, arm, image.emit, reject="@reject JUMPI", done="@done JUMP")
    fixed_remote.emit(reads, arm, image.emit)
    data = image.link()
    arms = tuple((tag, image.labels[names[name]], image.labels[names[name]+".body"], 4 + 32*n)
                 for name, (tag, n, _) in methods.items())
    targets = {tag: pc for tag, pc, _, _ in arms}
    prefix = bucket.prefix(targets, None, mode, gate=True)
    if len(prefix) != len(stub) or len(data) > 24576:
        raise ValueError("invalid runtime size")
    indices = tuple(i for i, name in enumerate(methods) if name in updates.rows)
    remote_names = {r.name for r in reads}
    remote_indices = tuple(i for i, name in enumerate(methods) if name in remote_names)
    # State values consumed by arithmetic and event payloads need
    # canonical word bounds beyond simple correspondence with storage.
    bounded = any(any(t[0] in ("add", "sub") for t in r["tests"]) or
                  any(x[0] == "slot" for log in r["logs"] for _, x in log["args"])
                  for r in updates.rows.values())
    return Runtime(prefix + data[len(stub):], mode, arms, indices, bounded, remote_indices)


def infer(module, methods, storage, *, indices=None):
    """Infer local actions from named repository declarations, optionally a subset."""
    fixed.validate_names(module, methods, storage)
    selection = ""
    if indices is not None:
        indices = list(indices)
        if any(type(i) is not int or i < 0 for i in indices):
            raise ValueError("expected nonnegative action indices")
        selection = f" selecting {indices}"
    fixed._lake("build", module, "FormalEVM.IR.Auto.InferUpdates", "FormalEVM.EVM.Keccak")
    source = (f"import {module}\n" + fixed_updates.DRIVER.read_text() +
              f"\n#eval {fixed_updates.EXPORT} (infer_updates {methods}{selection} using {storage})\n")
    return fixed_updates.Updates(json.loads(fixed._lake("env", "lean", "--stdin", source=source)))


def checked(module, methods, storage, events, *, namespace="InstalledUpdates"):
    """Compile an update-only module. Return (Runtime, Lean source) after kernel checking."""
    fixed.validate_names(module, methods, storage, events, namespace)
    updates = infer(module, methods, storage)
    runtime = compile_runtime(updates)
    fixed._lake("build", "FormalEVM.IR.Auto.UpdateReplay")
    source = f"import {module}\nimport FormalEVM.IR.Auto.UpdateReplay\n"
    source += runtime.certificate(methods=methods, storage=storage, events=events, namespace=namespace)
    fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)
    return runtime, source
