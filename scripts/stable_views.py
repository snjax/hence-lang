"""Untrusted lowering of Stable scalar views to EVM and checked Lean witnesses.

The base body speaks in labels. Insert aligned getter arms before seed, then
regenerate the dispatch and view paths from the final bytes. Source names
are confined to the DSL model, which the kernel checks against these headers.
"""
from dataclasses import dataclass
import json
from pathlib import Path
import sys

import router
import segments

ROOT = Path(__file__).resolve().parents[1]


@dataclass(frozen=True)
class Getter:
    index: int
    name: str
    field: str
    output: str
    selector: int


def _backend():
    if str(ROOT / "backend") not in sys.path:
        sys.path.insert(0, str(ROOT / "backend"))
    import stable
    return stable


def growth(getters):
    stable = _backend()
    return sum(stable.getter_size(g) for g in getters)


def _replace(text, before, after, count=1):
    if text.count(before) != count:
        raise ValueError(f"Stable witness template changed at {before!r}")
    return text.replace(before, after)


def _table(text, mode):
    if mode == "low":
        return text
    # MOD and mask occupy the same four bytes. MOD needs two extra gas.
    for before, after in (
        ("31 &&& s", f"s % {mode}"),
        ("Nat.lt_of_le_of_lt Nat.and_le_left (by decide)",
         f"Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < {mode})) (by decide)"),
        ("⟩ 29 ⟨entry", "⟩ 31 ⟨entry"), ("⟩ 40 ⟨entry", "⟩ 42 ⟨entry"),
        ("46,[s,table,s]", f"47,[{mode},table,s]"), ("48,[31,s,table,s]", f"48,[s,{mode},table,s]"),
        ("3) (b := ⟨49", "5) (b := ⟨49"),
    ):
        text = _replace(text, before, after)
    return text


def _fragments(labels, names, runtime):
    runs = []
    for name in names:
        runs.extend([(name + "Key", name + ".body", {"run": 0}, "", []),
                     (name + "Value", name + ".body", {"run": 1}, "packed", [])])
    return list(segments.resolve(runtime, labels, runs))


def _view(text, rows, fragments, runtime):
    # Derive costs and PCs from each straight-line run. The intervening
    # SLOAD has dynamic gas and touches exactly the shared supply slot.
    fees = {}
    for part in fragments:
        segments.segment(*part, code=runtime, fees=fees)
    suffixes = {
        "  | reserves | adminFees | totalShares": [],
        "  | .totalShares => .totalShares": [],
        '  | .totalShares => s (.scalar "shares")': [],
        "  | .totalShares => 5 + price st totalKey + 12 + 14": [],
        "  | .totalShares => st.touch totalKey": [],
        "  | totalShares => exact decide_eq_true (Nat.lt_trans rep.shares (by decide : 2^96 < 2^256))": [],
    }
    reads = []
    for i, (name, row) in enumerate(rows.items()):
        key, value = fragments[2*i:2*i+2]
        load = key[2]
        if runtime[load] != 0x54 or value[1] != load+1:
            raise ValueError("expected exactly one SLOAD between getter runs")
        if row.field == "provider":
            fit = "rep.owner"
            unpack = "rep.issued,supplyWord,unpackUpper _ rep.shares"
        else:
            fit = "(Nat.lt_trans rep.shares (by decide : 2^96 < 2^256))"
            unpack = "ite_eq_left (by decide),rep.issued,unpackSupply _ rep.shares"
        arms = (name, f".{name} => .{name}", f'.{name} => s (.scalar "{row.field}")',
                f".{name} => {fees[key[0]]} + price st totalKey + {fees[value[0]]} + 14",
                f".{name} => st.touch totalKey", f"{name} => exact decide_eq_true {fit}")
        for lines, arm in zip(suffixes.values(), arms, strict=True):
            lines.append("  | " + arm)
        reads.append(f"""  | {name} =>
    have load : Storage.Plain code i e ⟨{load},[totalKey],[]⟩ st (price st totalKey)
        ⟨{load+1},[st.current totalKey],[]⟩ (st.touch totalKey) := Storage.loadStep rfl (by simp)
    have part := Storage.join (Storage.join ({key[0]} i e st) load) ({value[0]} i e _ _)
    rw [{unpack}] at part
    exact Storage.join part (respond i e _ _)
""")
    for anchor, lines in suffixes.items():
        text = _replace(text, anchor, "\n".join([anchor, *lines]))
    return _replace(text, "\ntheorem last ", "".join(reads) + "\ntheorem last ")


def _metadata(link, runtime):
    """Recover the ABI and PC witnesses without invoking an assembler on replay.

    Bound the symbolic executor to the ordinary view fragments and the two
    supported packed projections. The kernel independently checks all bytes
    used in the paths, including the manifest's proposed selector and slot.
    """
    backend = _backend()
    methods, _, mode = backend.dispatch(link.getters)
    template = json.loads((ROOT / "backend/stable.json").read_text())
    base = template["labels"]
    labels = {name: link.pc(pc) for name, pc in base.items() if pc <= base["seed.body"]}
    if len(runtime) != link.pc(1667) or labels["seed"] > 510:
        raise ValueError("Stable runtime size or compact table overflow")
    prefix = segments.read_code(ROOT / "backend/stable.runtime.hex")
    if runtime[54:152] != prefix[54:152]:
        raise ValueError("unsupported Stable view instruction")
    pc = labels["seed"] - growth(link.getters)
    for i, row in enumerate(link.getters):
        name = f"getter{i}"
        labels[name] = pc
        guard = bytes.fromhex("6004361017") if row.selector % 256 == 0 else b""
        start = labels[name + ".body"] = pc + 10 + len(guard)
        # DEST PUSH4 selector XOR [size check] PUSH1 reject JUMPI. Read the actual bytes
        # before decoding any stack expressions or traversing control flow.
        if (runtime[pc:pc+2] != b"\x5b\x63" or
                int.from_bytes(runtime[pc+2:pc+6], "big") != row.selector or
                runtime[pc+6:start] != b"\x18" + guard + bytes.fromhex("603657")):
            raise ValueError(f"unsupported Stable getter header at {pc}")
        end = pc + backend.getter_size(row)
        # PUSH0 NOT SLOAD, extract the high or low field, PUSH1 reply JUMP.
        # ALIGN2 can leave a single zero byte after the terminal jump.
        body = {"provider": "5f195460601c609156", "shares": "5f195460a01b60a01c609156"}
        if runtime[start:end] != bytes.fromhex(body[row.field]).ljust(end-start, b"\x00"):
            raise ValueError(f"unsupported Stable getter body at {start}")
        pc = end
    return dict(methods=methods, labels=labels, mode=mode, shift=template["shift"])


def specialize(part, text, link, runtime):
    """Return (relocate afterwards, generated source), or None for an unchanged module."""
    if not link.getters or part not in ("Methods", "Table", "Paths", "Dispatch", "ViewPaths", "View", "Certified"):
        return None
    meta = _metadata(link, runtime)
    names = list(meta["methods"])
    rows = {f"getter{i}": g for i, g in enumerate(link.getters)}
    if part == "Methods":
        return False, router.methods("Stable", names, meta)
    if part == "Paths":
        return False, router.paths("Stable", names, meta)
    if part == "Table":
        return False, _table(text, meta["mode"])
    if part == "Dispatch":
        if router.sized(meta):
            text = _replace(text, "(binding m).2.2.2", "(binding m).2.2")
            text = _replace(text, "⟨id,size,last,_⟩", "⟨id,size,_⟩")
            text = _replace(text, "Proof.Router.check id size last", "Proof.Router.checkSized id size")
        pattern = " | ".join("." + n for n in ["totalShares", *rows])
        return False, _replace(text, ".totalShares => []", pattern + " => []", 2)
    if part == "Certified":
        cases = "".join(f"  | {name} => exact read .{name} dec\n" for name in rows)
        return True, _replace(text, "  | seed =>", cases + "  | seed =>")
    fragments = _fragments(meta["labels"], rows, runtime)
    if part == "ViewPaths":
        spec = json.loads(Path(__file__).with_suffix(".json").read_text())
        spec.pop("runtime")
        spec["fragments"].extend(fragments)
        return False, segments.render(**spec, code=runtime)
    return False, _view(text, rows, fragments, runtime)
