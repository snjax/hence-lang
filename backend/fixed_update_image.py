"""Build and certify standalone runtimes composed of local Fixed actions.

The generated certificate starts with the *linked bytes*. The selectors,
widths, slots, guards, assignments and event arguments are rechecked against
the public Lean definitions, independently of the candidate plan.
"""
from dataclasses import dataclass
import re

from . import bucket, generate, lift


@dataclass(frozen=True)
class Runtime:
    code: bytes
    mode: str | int
    arms: tuple  # (selector, entry PC, body PC, calldata width) per endpoint

    def certificate(self, *, methods, storage, events, namespace="InstalledUpdates"):
        """Append to a module importing IR.Auto.UpdateReplay and the original endpoints."""
        for name in (methods, storage, events, namespace):
            if not re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*(?:\.[a-zA-Z_][a-zA-Z_0-9]*)*", name):
                raise ValueError("expected a Lean identifier")
        mode = f".divisor {self.mode}" if isinstance(self.mode, int) else "." + self.mode
        entries = ", ".join(f"⟨{tag},{pc}⟩" for tag,pc,_,_ in self.arms)
        tags = [tag for tag,_,_,_ in self.arms]
        widths = [width for _,_,_,width in self.arms]
        hints = ",\n  ".join(lift.guarded(self.code, body) for _,_,body,_ in self.arms)
        return f"""
namespace {namespace}
open FormalEVM IR IR.Auto IR.Auto.FrameProof
set_option maxRecDepth 32000
set_option maxHeartbeats 80000000

def code : EVM.Bytes := {list(self.code)}
def table : Bucket.Plan := {{ mode := {mode}, methods := [{entries}], fallback := none }}
def rows : List FixedEntry.Row := table.methods.zip {widths}
def traces : List WidthGuard.Trace := [
  {hints}]

theorem destinations : EVM.jumpdests code = {generate.jumpdests(self.code)} := by decide +kernel
theorem wiring : {methods}.map (fun d => FixedEntry.tag d.header) = {tags} := by decide +kernel
theorem entry : FixedEntry.Checked code table ({methods}.map DSL.Fixed.Endpoint.header) rows :=
  ⟨by verify_gated_router destinations,rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem certified : IR.Auto.Update.Verified code table {storage} {events} {methods} :=
  IR.Auto.Update.certify {list(range(len(tags)))} traces entry destinations wiring
    rfl rfl (by verify_guard_paths) (by replay_guarded [{storage}])

end {namespace}
"""


def compile_runtime(updates):
    """A closed dispatcher with one protected arm per source endpoint."""
    generate.OPS.setdefault("LOG1", 0xa1)
    tags = [row["selector"] for row in updates.rows.values()]
    if not tags or len(set(tags)) != len(tags):
        raise ValueError("expected distinct method selectors in a nonempty table")
    mode = bucket.choose(tags, False)
    stub = bucket.prefix(dict.fromkeys(tags, 0), None, mode, gate=True)
    image = generate.Image()
    image.emit("0 " * 56 + "reject: " + "0 " * (len(stub)-56) + "done: DEST 0 0 TSTORE STOP")
    widths = []

    def arm(name, checks):
        label = f"arm{len(widths)}"
        width = 4 + 32 * len(updates.rows[name]["types"])
        if width >= 256:
            raise ValueError("Fixed arm gate expects a one-byte calldata width")
        widths.append(width)
        size = f"{width} SIZE LT OR" if width > 4 else ""
        image.emit(f"{label}: DEST POP VALUE {size} @reject JUMPI {label}.body: {checks} 1 0 TSTORE")

    for name in updates.names:
        updates.emit(name, arm, image.emit, reject="@reject JUMPI", done="@done JUMP")
    data = image.link()
    arms = tuple((tag, image.labels[f"arm{i}"], image.labels[f"arm{i}.body"], widths[i])
                 for i, tag in enumerate(tags))
    targets = {tag: pc for tag,pc,_,_ in arms}
    prefix = bucket.prefix(targets, None, mode, gate=True)
    if len(prefix) != len(stub) or len(data) > 24576:
        raise ValueError("invalid runtime size")
    return Runtime(prefix + data[len(stub):], mode, arms)
