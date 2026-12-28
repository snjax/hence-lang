"""Code that can be replaced.

The account keeps the code of its first version. The word at `SEAT` names the
version that runs and the address of its code, or is zero. Version `n` starts
with a fixed prologue. If a later version runs, the prologue gives the whole
call to its code by DELEGATECALL. The method that upgrades ends in the second
part of the prologue: it gives the same call to the next code, which changes
the storage and writes its own number, and it fails unless that has happened.

The next version finds the seat with the number of the version before it. Its
method of the same name writes the new fields then. A table that the upgrade
takes over whole stays where it is, so the method writes a fixed number of words.
A new table with keys gets a tag that no table had before. It is not written:
the certificate proves that the first version leaves its places at zero.

The checker does not follow the two calls of the prologue. It reads the code with one byte
changed in each part, see `mask`, and a theorem says what the real bytes do
there, for every version and every contract.
"""
from .evm import assemble, push

NAME = "$version"               # the table of the specification, see Hence/Core/Spec/Host.lean
SEAT = (1 << 161) - 1           # the last word below the hashed region
HANDOVER = "$handover"
FORWARD, HANDED, BEGIN = 36, 59, 118
WARDS = {FORWARD: 0xfd, HANDED: 0x00}


def prologue(n):
    """The fixed code before the dispatcher of version `n`."""
    if not 0 < n < 256:
        raise ValueError(f"version {n}")
    seat, later = push(SEAT) + b"\x54", bytes([0x60, n, 0x10])
    return [seat + b"\x80\x60\xa0\x1c" + later + b"\x15", ("ref", "$here"), b"\x57",
            b"\x5f\x5f\x36\x5f\x5f\x37\x36\x5f\x84\x5a\xf4\x3d\x5f\x5f\x3e\x5f\x3d\x91", ("ref", "$fine"), b"\x57\xfd",
            ("label", "$fine"), b"\xf3",
            ("label", HANDOVER), b"\x5f\x5f\x60\x24\x5f\x60\x24\x5f\x5f\x37\x60\x04\x35\x5a\xf4",
            seat + b"\x60\xa0\x1c" + later + b"\x16", ("ref", "$done"), b"\x57\x3d\x5f\x5f\x3e\x3d\x5f\xfd",
            ("label", "$done"), b"\x00", ("label", "$here"), b"\x50"]


def mask(code):
    """The code as the checker reads it: both hand-overs end the call."""
    out = bytearray(code)
    for at, byte in WARDS.items():
        out[at] = byte
    return bytes(out)


def lower(version, was=None, clock=None, *, estimates=True):
    """The program of a version, from what `core_spec.lean --version` prints, and the places of its storage.

    `was` holds the hints of the version that it replaces. Without them no layout is fixed and the places are None.
    With `clock` block times are below 2^clock.
    """
    from . import stock
    from .ir import IRError
    gate = version["upgradeable"]
    whole = bool(gate or version["upgrade"])    # the other version may lack the invariant, so every field has a slot
    program, _ = stock.lower(version["host"], clock=clock, slots=whole, estimates=estimates)
    if whole:
        for b in bodies(program):
            alone(b)
    if version["upgrade"]:
        if gate:
            raise IRError("a second version that can be upgraded again is not supported yet, so there are at most two versions")
        try:
            return follow(program, version, was, clock)
        except IRError as exc:
            # What belongs to no single line belongs to the upgrade as a whole.
            raise IRError(str(exc) if str(exc).startswith("line ") else f"line {version['upgrade']['line']}: {exc}") from exc
    if gate:
        program.version = version["number"]
        for m in program.methods:
            m.handover = m.signature == gate["method"]
    return program, None


# --- The second version ---------------------------------------------------

OLD = "$old:"       # families of the method that changes the storage


def rename(nodes, names):
    """Give fields to other families. `names` maps a family and a field."""
    for n in nodes:
        if "family" in n.attrs:
            n.attrs["family"] = names.get((n.attrs["family"], n.attrs.get("field", "")), n.attrs["family"])
        for b in n.blocks:
            rename(b, names)


def bodies(program):
    return [m.body for m in [program.constructor, *program.methods, program.receive, *program.functions.values()] if m]


def alone(nodes):
    from .ir import IRError
    for n in nodes:
        if n.op in ("call", "staticcall", "create", "loop"):
            raise IRError(f"line {n.line}: upgrades are not supported yet for a contract that calls others or needs a loop")
        for b in n.blocks:
            alone(b)


def places_of(families, hints):
    """The places that the hints of a package describe."""
    from .ir import IRError, scalar_bits
    from .layout import Field, Place
    out = {}
    for d in hints["families"]:
        f = families.get(d["name"])
        if f is None:
            raise IRError(f"the package of the old version has a table {d['name']} that its source does not have")
        kind = d["class"]
        fields = tuple(Field(**x) for x in d["fields"])
        if any(x.shift or x.bits != 256 for x in fields):
            raise IRError("an upgrade of packed storage is not supported yet")
        if kind == "row" and d["keyBits"] != list(map(scalar_bits, f.keys)):
            raise IRError(f"wrong row widths for {f.name}")
        bank = kind in ("direct", "row")
        base = d["slot"] if kind == "scalar" else int(d["base"], 0) if bank else d["tag"]
        out[d["name"]] = Place(d["name"], kind, base, f.keys, fields, stride=int(d["stride"], 0) if bank else 1 << 162,
                               joined=kind == "hashed" and d["tagBytes"] == 12)
    return out


def vacant(places):
    """Slots among the scalars that no place uses, in ascending order."""
    from .ir import scalar_bits
    used = set()
    for p in places:
        offsets = {f.offset for f in p.fields}
        if p.kind == "scalar":
            used |= {range(p.base+o, p.base+o+1) for o in offsets}
        elif p.kind == "direct":
            used |= {range(p.base+p.stride*o, p.base+p.stride*o+(1 << scalar_bits(p.keys[0]))) for o in offsets}
        elif p.kind == "row":
            used |= {range(p.base+p.stride*o, p.base+p.stride*(o+1)) for o in offsets}
    at = 0
    while True:
        hit = [u for u in used if at in u]
        if hit:
            at = max(u.stop for u in hit)
            continue
        yield at
        at += 1


def empty(families, blank, places, was):
    """Places for the new tables with keys. Nobody can clear them, so each gets a tag that no table had before."""
    from .ir import IRError
    from .layout import Field, Place, narrow
    tag = 1+max((p.base for p in places.values() if p.kind == "hashed"), default=-1)
    joined = was["layout"]["tagBytes"] == 12
    for n, f in families.items():
        if n not in blank:
            continue
        if joined and not narrow(f.keys[0]):
            raise IRError(f"upgrades do not support {n.removeprefix('$new.')} yet: in this storage the first key of every table is "
                          f"an address or shorter, and {f.keys[0]} is longer")
        places[n] = Place(n, "hashed", tag, f.keys, (Field(f.fields[0][0], 0, 0, 256),), joined=joined)
        tag += 1


def follow(program, version, was, clock=None):
    """The program of a second version whose method `gate` changes the storage of the first one."""
    from . import ir, layout, stock, texts
    from .ir import IRError
    move, places = version["move"], {}
    if was is None:
        raise IRError(f"{program.name} replaces {version['upgrade']['from']}, whose package is missing")
    # A string has several words, and the certificate does not follow them from one version to the next.
    for spec in move["spec"], version["host"]:
        for t in spec["tables"]:
            if texts.is_text(t["value"]):
                raise IRError(f"upgrades do not support strings in the storage yet, such as {t['name']}")
    mover, _ = stock.lower(move["spec"], clock=clock)
    fresh = set(move["new"])
    olds = {n: f for n, f in mover.families.items() if not fresh & {x for x, _ in f.fields}}
    before = places_of(olds, was)
    empty(olds, move["blank"], before, was)
    if set(before) != set(olds):
        raise IRError(f"the package of the old version has no place for {', '.join(sorted(set(olds)-set(before)))}")
    free = vacant(before.values())
    for n, f in mover.families.items():
        if n not in olds:
            for k, (x, _) in enumerate(f.fields):       # one place for each, and all of them have no key
                before[x] = layout.Place(x, "scalar", next(free), (), (layout.Field(x, 0, 0, 256),))
    if any(p.kind == "scalar" and p.name != NAME and max(p.base+f.offset for f in p.fields) >= SEAT for p in before.values()):
        raise IRError("no storage is left for the new fields")
    at = {f.name: (p, f) for p in before.values() for f in p.fields}
    # The changed storage, in families of its own.
    names, families = {}, {}
    for n, f in mover.families.items():
        for x, bits in f.fields:
            home = OLD + at[x][0].name
            names[n, x] = home
            families.setdefault(home, ir.Family(home, f.keys, ()))
            families[home].fields += (x, bits),
    for b in bodies(mover):
        rename(b, names)
    # Every field of the new version stands where the changed storage has it.
    names, kept = {}, {}
    for n, f in program.families.items():
        for x, bits in f.fields:
            p, old = at[move["places"][x]]
            home = n if all(at[move["places"][y]][0] is p for y, _ in f.fields) else f"{n}/{p.name}"
            names[n, x] = home
            family, fields = kept.setdefault(home, (ir.Family(home, f.keys, ()), []))
            family.fields += (x, bits),
            fields.append((p, layout.Field(x, old.offset, 0, 256)))
    for home, (family, fields) in kept.items():
        p = fields[0][0]
        lost = {f.offset: f.name for f in p.fields} | {f.offset: None for _, f in fields}
        if any(lost.values()):
            raise IRError(f"upgrades do not support dropping {next(filter(None, lost.values()))} yet while other fields of the same entries stay")
        places[home] = layout.Place(home, p.kind, p.base, family.keys, tuple(f for _, f in fields), stride=p.stride, joined=p.joined)
    for b in bodies(program):
        rename(b, names)
    layout.check(places.values())
    layout.check(before.values())
    program.families = {n: f for n, (f, _) in kept.items()} | families
    places |= {OLD+n: layout.replace(p, name=OLD+n) for n, p in before.items()}
    gate = mover.methods[0]
    if mover.functions:
        for b in bodies(mover):
            retarget(b)
        program.functions |= {OLD+n: f for n, f in mover.functions.items()}
    program.methods = [gate if m.signature == gate.signature else m for m in program.methods]
    program.follows = {"method": gate.signature, "blank": move["blank"], **{k: was["layout"][k] for k in ("tagBytes", "fieldBits")}}
    ir.validate(program)
    return program, places


def retarget(nodes):
    for n in nodes:
        if "function" in n.attrs:
            n.attrs["function"] = OLD + n.attrs["function"]
        for b in n.blocks:
            retarget(b)


assert len(assemble(prologue(1))[0]) == BEGIN
