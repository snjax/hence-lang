"""The packed scalar plan format, independent of search and code generation."""
from dataclasses import dataclass, field


@dataclass(frozen=True)
class Pair:
    low: str
    high: str
    bits: int
    bias: int

    def __post_init__(self):
        if (not all(type(k) is str and k for k in (self.low, self.high)) or self.low == self.high
                or type(self.bits) is not int or not 0 < self.bits < 256
                or type(self.bias) is not int or not 0 <= self.bias < 2**256):
            raise ValueError("invalid packed scalar pair")

    @property
    def radix(self):
        return 1 << self.bits

    def low_lean(self, word):
        return f"({word}%{self.radix})"

    def high_lean(self, word):
        n = f"({word}/{self.radix})"
        return f"({n}+{self.bias})" if self.bias else n


@dataclass
class Locked:
    slots: dict
    packing: tuple[Pair, ...]
    banks: tuple[str, ...] = ()
    wide: dict = field(default_factory=dict)


def read_wide(plan, packing):
    slots = plan["slots"]
    wide = plan.get("wide", {})
    if "wide" not in plan:
        return {}
    if (not wide or not isinstance(wide, dict) or not set(wide) <= set(slots)
            or any(type(i) is not int or not 0 <= i < 256 for i in wide.values())
            or any(type(i) is not int for i in slots.values())
            or len(set(wide.values()) | set(slots.values())) != len(slots) + len(wide)
            or (wide and packing)):
        raise ValueError("invalid two-word storage layout")
    return wide


def bank_order(plan, fields):
    """Physical bank i starts at (i+1) << 160. Legacy plans use declaration order."""
    order = plan.get("banks", list(fields))
    if (not isinstance(order, list) or len(order) != len(fields) or len(order) > 255
            or any(not isinstance(k, str) or not k for k in order)
            or len(set(order)) != len(order) or set(order) != set(fields)
            or ("banks" in plan and not order)):
        raise ValueError("expected one bank per entity field")
    return tuple(order)


def read(plan):
    if "packing" not in plan:
        return ()
    rows = plan["packing"]
    if not isinstance(rows, list) or not rows:
        raise ValueError("expected non-empty packed scalar list")
    pairs = []
    seen = set()
    for row in rows:
        if not isinstance(row, dict) or set(row) != {"low", "high", "bits", "bias"}:
            raise ValueError("invalid packed scalar layout")
        pair = Pair(**row)
        if (pair.low not in plan["slots"] or pair.high in plan["slots"]
                or seen.intersection((pair.low, pair.high))):
            raise ValueError("overlapping or missing packed slots")
        pairs.append(pair)
        seen.update((pair.low, pair.high))
    return tuple(pairs)


def physical(pairs, packing):
    """Boot writes physical words. The source still assigns individual fields."""
    values = dict(pairs)
    for p in packing:
        x, y = values.get(p.low, 0), values.pop(p.high, 0)
        if (x is None or y is None or not 0 <= x < p.radix
                or not p.bias <= y < p.bias + (1 << (256 - p.bits))):
            raise ValueError("constructor value is outside its packed range")
        values[p.low] = x + (y - p.bias) * p.radix
    return list(values.items())


def decoded(image, key, stored=None):
    """Translate a logical field to the Nat observation of an actual EVM store."""
    def word(name):
        i = image.slots[name]
        return (stored or {}).get(str(i), f"(s.current {i})")

    if key in image.wide:
        i = image.wide[key]
        hi = (stored or {}).get(str(i), f"(s.current {i})")
        return f"({word(key)} + modulus*{hi})"
    for p in image.packing:
        if key == p.low:
            return p.low_lean(word(key))
        if key == p.high:
            return p.high_lean(word(p.low))
    return word(key)
