"""Emit a Lean byte image with a kernel-checked fast path for suffix checks."""


def image(runtime, start, *, chunk=512, packed=False):
    """Expose code.drop start without asking the reducer to walk its prefix.

    The byte sequence is written once. Right-associated append keeps folding
    the complete image (for jumpdests) linear in the number of bytes.
    The optional packed representation uses the exact width and hex bytes
    as a big-endian literal to avoid elaborating one OfNat per byte.
    """
    if type(start) is not int or not 0 <= start <= len(runtime):
        raise ValueError("region offset outside image")
    if type(chunk) is not int or chunk <= 0:
        raise ValueError("invalid chunk size")
    definitions = []

    def sequence(data):
        names = []
        for i in range(0, len(data), chunk):
            b = data[i:i + chunk]
            name = f"bytes_{len(definitions)}"
            if packed:
                value = f"EVM.write {len(b)} 0x{b.hex()}"
            else:
                rows = ",\n  ".join(",".join(map(str, b[k:k+24])) for k in range(0, len(b), 24))
                value = f"[\n  {rows}]"
            definitions.append(f"private def {name} : EVM.Bytes := {value}")
            names.append(name)
        if not names:
            return "[]"
        return " ++ (".join(names) + ")" * (len(names) - 1)

    prefix, suffix = sequence(runtime[:start]), sequence(runtime[start:])
    reduce = "simp only [List.length_append] <;> " if start > chunk else ""
    definitions.append(f"""def regionBytes : EVM.Bytes := {suffix}

def code : EVM.Bytes := ({prefix}) ++ regionBytes

theorem regionStart : code.drop {start} = regionBytes := by
  unfold code
  apply List.drop_left'
  {reduce}decide +kernel""")
    return "\n\n".join(definitions) + "\n\n"
