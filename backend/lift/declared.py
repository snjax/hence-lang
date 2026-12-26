"""Events, errors, methods and names of types that the sources of a contract declare.

A compiler leaves some of them out of the ABI: the methods of other contracts, and in older versions the events and errors of a library.
The result has the form of an ABI, with a record written as "(uint256,address)". It is only a proposal for names. The code holds the hash
of the whole signature, and a declaration counts where this hash is the same. What a method answers has no hash. If the source is wrong
about that, the draft is wrong too, and the comparison with the code finds it.
"""
import re

from ..core.evm import keccak

SKIP = re.compile(r'"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'|//[^\n]*|/\*.*?\*/', re.S)
WORD = r"[A-Za-z_$][\w$]*"
SCOPE = re.compile(rf"\b(?:contract|interface|library)\s+({WORD})[^{{;]*\{{")
PLAIN = re.compile(r"(?:u?int(?:8|16|24|32|40|48|56|64|72|80|88|96|104|112|120|128|136|144|152|160|168|176|184|192|200|208|216|224|232|240|248|256)"
                   r"|bytes(?:[12]?\d|3[0-2])?|address|bool|string|decimal)$")


def split(text):
    """The parts between the commas that stand in no bracket."""
    out, depth, start = [], 0, 0
    for i, c in enumerate(text):
        depth += (c in "([{")-(c in ")]}")
        if c == "," and depth == 0:
            out.append(text[start:i])
            start = i+1
    return [x.strip() for x in (*out, text[start:]) if x.strip()]


def closing(text, i):
    """The place of the bracket that closes the one at I, or the end."""
    depth = 0
    for j in range(i, len(text)):
        depth += (text[j] in "([{")-(text[j] in ")]}")
        if depth == 0:
            return j
    return len(text)


class Names:
    """The types and constants that all the files declare. A name can mean something else in every contract."""
    def __init__(self):
        self.types, self.numbers = {}, {}

    def put(self, scope, name, what):
        self.types.setdefault((scope, name), what)
        self.types.setdefault(("", name), what)

    def type(self, t, scope, depth=0):
        """The type T as the ABI writes it, or None."""
        t = re.sub(r"\s+", "", t)
        if depth > 20:      # a record that holds itself has no place in an ABI
            return None
        if m := re.match(r"(.*)\[([^\[\]]*)\]$", t):
            inner, n = self.type(m[1], scope, depth+1), m[2]
            n = n if n.isdigit() or not n else self.numbers.get(n)
            return None if inner is None or n is None else f"{inner}[{n}]"
        if t in ("uint", "int"):
            return t+"256"
        if PLAIN.match(t):
            return t
        around, _, name = t.rpartition(".")
        what = self.types.get((around or scope, name)) or self.types.get(("", name))
        if what is None:
            return None
        kind, x, home = what
        if kind == "same":
            return self.type(x, home, depth+1)
        parts = [self.type(y, home, depth+1) for y in x]
        return None if None in parts else f"({','.join(parts)})"


def value(text, names, scope):
    """One parameter of Solidity, or None."""
    indexed = re.search(r"\bindexed\b", text) is not None
    m = re.match(rf"\s*({WORD}(?:\s*\.\s*{WORD})*(?:\s*\[[^\]]*\])*)(.*)$", text, re.S)
    if not m or m[1] in ("mapping", "function") or (t := names.type(m[1], scope)) is None:
        return None
    rest = [x for x in re.findall(WORD, m[2]) if x not in ("indexed", "memory", "calldata", "storage", "payable")]
    return {"name": rest[0] if rest else "", "type": t, "indexed": indexed}


def solidity(texts):
    files, names, out = [], Names(), []
    for text in texts:
        text = SKIP.sub(lambda m: '""' if m[0][0] in "\"'" else " ", text)
        scopes = [(m.end()-1, closing(text, m.end()-1), m[1]) for m in SCOPE.finditer(text)]

        def scope(i, scopes=scopes):
            return next((n for a, b, n in scopes if a < i < b), "")
        files.append((text, scope))
        for _, _, n in scopes:
            names.put("", n, ("same", "address", ""))
        for m in re.finditer(rf"\benum\s+({WORD})\s*\{{", text):
            names.put(scope(m.start()), m[1], ("same", "uint8", ""))
        for m in re.finditer(rf"\btype\s+({WORD})\s+is\s+(\w+)\s*;", text):
            names.put(scope(m.start()), m[1], ("same", m[2], ""))
            out.append({"type": "type", "name": ".".join(filter(None, (scope(m.start()), m[1]))), "is": names.type(m[2], ""), "inputs": []})
        for m in re.finditer(rf"\bstruct\s+({WORD})\s*\{{([^{{}}]*)\}}", text):
            fields = [re.sub(rf"\s+{WORD}\s*$", "", x.strip()) for x in m[2].split(";") if x.strip()]
            names.put(scope(m.start()), m[1], ("record", fields, scope(m.start())))
        for m in re.finditer(rf"\bconstant\b[^=;]*?({WORD})\s*=\s*(\d+)\s*;", text):
            names.numbers.setdefault(m[1], m[2])
    for text, scope in files:
        for m in re.finditer(rf"\b(event|error|function)\s+({WORD})\s*\(", text):
            end, here = closing(text, m.end()-1), scope(m.start())
            inputs = [value(x, names, here) for x in split(text[m.end():end])]
            if None in inputs:
                continue
            e = {"type": m[1], "name": m[2], "inputs": inputs}
            head = re.match(r"[^;{]*", text[end+1:])[0]
            if m[1] == "event":
                e["anonymous"] = "anonymous" in head.split()
            if m[1] == "function":
                r = re.search(r"\breturns\s*\(", text[end+1:end+1+len(head)])
                a = end+1+r.end() if r else 0
                e["outputs"] = [value(x, names, here) for x in split(text[a:closing(text, a-1)])] if r else []
                if None in e["outputs"] or re.search(r"\b(?:internal|private)\b", head):
                    continue
                e["stateMutability"] = next((x for x in ("view", "pure", "payable") if re.search(rf"\b{x}\b", head)), "nonpayable")
            out.append(e)
    return out


def vyper(texts):
    out = []
    for text in texts:
        text = re.sub(r"#[^\n]*", "", text)
        names = Names()
        for m in re.finditer(rf"^({WORD})\s*:\s*(?:public\s*\(\s*)?constant\s*\(\s*\w+\s*\)\)?\s*=\s*(\d+)\s*$", text, re.M):
            names.numbers[m[1]] = m[2]
        for m in re.finditer(rf"^(?:interface|contract|class)\s+({WORD})\s*(?:\(\s*\))?\s*:", text, re.M):
            names.put("", m[1], ("same", "address", ""))
        for m in re.finditer(rf"^struct\s+({WORD})\s*:\s*\n((?:[ \t]+[^\n]*\n|\s*\n)*)", text, re.M):
            names.put("", m[1], ("record", [x.split(":")[1] for x in m[2].splitlines() if ":" in x], ""))
        for m in re.finditer(rf"^[ \t]+def\s+({WORD})\s*\(", text, re.M):     # methods of the contract itself stand at the margin
            end = closing(text, m.end()-1)
            rest = re.match(r"\s*(?:->\s*([^:]+?))?\s*:\s*(\w+)", text[end+1:])
            if not rest:
                continue
            given = [x.partition(":") for x in split(text[m.end():end])]
            inputs = [{"name": n.strip(), "type": names.type(t.partition("=")[0], "")} for n, _, t in given]
            answers = split(rest[1][1:-1] if rest[1].startswith("(") else rest[1]) if rest[1] else []
            outputs = [{"name": "", "type": names.type(t, "")} for t in answers]
            if all(x["type"] for x in inputs+outputs):
                how = {"constant": "view", "modifying": "nonpayable"}.get(rest[2], rest[2])
                out.append({"type": "function", "name": m[1], "inputs": inputs, "outputs": outputs, "stateMutability": how})
    return out


def sources(folder, build):
    """The files of a contract. The samples in tests/compiled share theirs."""
    if (folder/"sources").is_dir():
        return sorted(p for p in (folder/"sources").rglob("*") if p.is_file())
    here = folder.resolve().parent.parent/"sources"
    return [p for x in (build.get("sources") or {}).values() if ".." not in x and (p := here/x).is_file()]


def constants(files):
    """Words that a constant of the sources can be: the hash of a text, or a long number."""
    out = set()
    for text in (p.read_text(errors="replace") for p in files):
        out |= {int.from_bytes(keccak(x.encode()), "big") for x in re.findall(r'\bkeccak256\(\s*(?:b|bytes\s*\(\s*)?"([^"\\\n]*)"', text)}
        out |= {int(x, 16) for x in re.findall(r"\b0x[0-9a-fA-F]{9,64}\b", text)}
    return out


def declared(files):
    """The declarations in the sources of a contract, each one once."""
    texts = {k: [p.read_text(errors="replace") for p in files if p.suffix == k] for k in (".sol", ".vy", ".vyi")}
    seen = {}
    for e in solidity(texts[".sol"])+vyper(texts[".vy"]+texts[".vyi"]):
        seen.setdefault((e["type"], e["name"], tuple(x["type"] for x in e["inputs"])), e)
    return list(seen.values())
