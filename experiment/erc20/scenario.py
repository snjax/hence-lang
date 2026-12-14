"""Независимое описание ожидаемого поведения на математических целых."""
from dataclasses import dataclass
from itertools import product

ZERO = "0x" + "00" * 20
MAX = 2**256 - 1


def word(value):
    return f"{int(value, 16) if isinstance(value, str) else value:064x}"


def encoded_string(value):
    raw = value.encode()
    return "0x" + word(32) + word(len(raw)) + raw.hex() + "00" * (-len(raw) % 32)


@dataclass(frozen=True)
class Case:
    label: str
    sender: str
    method: str
    args: tuple = ()
    value: int = 0
    tail: str = ""

    def encode(self, selectors):
        if self.method == "invalid":
            return "0x" + self.tail
        return "0x" + selectors[self.method] + "".join(map(word, self.args)) + self.tail


def scenarios(accounts, supply):
    # Для этого набора нужен запас на несколько переводов и граничное значение supply + 1.
    if not 1_000 <= supply < MAX:
        raise ValueError("Измерения рассчитаны на 1000 ≤ supply < 2^256 − 1")
    a, b, c = accounts
    yield Case("metadata.name", a, "name")
    yield Case("metadata.symbol", b, "symbol")
    yield Case("metadata.decimals", c, "decimals")
    yield Case("supply", a, "totalSupply")
    yield Case("balance.initial", a, "balanceOf", (a,))
    yield Case("balance.zeroAddress", a, "balanceOf", (ZERO,))
    yield Case("allowance.initial", b, "allowance", (a, b))
    yield Case("transfer.new", a, "transfer", (b, 100))
    yield Case("transfer.existing", a, "transfer", (b, 50))
    yield Case("transfer.zero", a, "transfer", (c, 0))
    yield Case("transfer.zeroEmpty", c, "transfer", (b, 0))
    yield Case("transfer.self", b, "transfer", (b, 150))
    yield Case("transfer.selfInsufficient", b, "transfer", (b, 151))
    yield Case("transfer.insufficient", a, "transfer", (c, supply + 1))
    yield Case("transfer.exceedsSupply", c, "transfer", (b, MAX))
    yield Case("transfer.invalidReceiver", a, "transfer", (ZERO, 0))
    yield Case("transfer.receiverFirst", c, "transfer", (ZERO, 1))
    yield Case("transferFrom.noApproval", b, "transferFrom", (a, c, 1))
    yield Case("transferFrom.noApprovalZeroValue", b, "transferFrom", (a, c, 0))
    yield Case("transferFrom.invalidApprover", b, "transferFrom", (ZERO, c, 0))
    yield Case("transferFrom.allowanceFirst", b, "transferFrom", (ZERO, ZERO, 1))
    yield Case("approve.invalidSpender", a, "approve", (ZERO, 1))
    yield Case("approve.finite", a, "approve", (b, 90))
    yield Case("approve.change", a, "approve", (b, 100))
    yield Case("allowance.finite", c, "allowance", (a, b))
    yield Case("transferFrom.exceedsApproval", b, "transferFrom", (a, c, 101))
    yield Case("transferFrom.invalidReceiver", b, "transferFrom", (a, ZERO, 10))
    yield Case("transferFrom.self", b, "transferFrom", (a, a, 5))
    yield Case("transferFrom.partial", b, "transferFrom", (a, c, 40))
    yield Case("transferFrom.finiteZero", b, "transferFrom", (a, c, 0))
    yield Case("transferFrom.consume", b, "transferFrom", (a, b, 55))
    yield Case("approve.overBalance", c, "approve", (b, 50))
    yield Case("transferFrom.insufficient", b, "transferFrom", (c, a, 41))
    yield Case("transferFrom.selfInsufficient", b, "transferFrom", (c, c, 41))
    yield Case("allowance.afterRevert", b, "allowance", (c, b))
    yield Case("approve.revoke", c, "approve", (b, 0))
    yield Case("approve.infinite", a, "approve", (b, MAX))
    yield Case("transferFrom.infinite", b, "transferFrom", (a, c, 20))
    yield Case("transferFrom.infiniteZero", b, "transferFrom", (a, b, 0))
    yield Case("transferFrom.infiniteSelf", b, "transferFrom", (a, a, 50))
    yield Case("transferFrom.infiniteInsufficient", b, "transferFrom", (a, b, MAX))
    yield Case("allowance.infinite", a, "allowance", (a, b))
    yield Case("transferFrom.ownerNoApproval", a, "transferFrom", (a, b, 1))
    yield Case("approve.self", a, "approve", (a, 10))
    yield Case("transferFrom.allEqual", a, "transferFrom", (a, a, 10))
    yield Case("transfer.drain", c, "transfer", (b, 60))
    yield Case("transfer.trailing", b, "transfer", (a, 1), tail="abcdef")
    yield Case("abi.nonpayable", a, "transfer", (b, 1), value=1)
    yield Case("abi.empty", a, "invalid")
    yield Case("abi.unknown", a, "invalid", tail="ffffffff")
    yield Case("abi.short", a, "invalid", tail="a9059cbb" + word(b))
    yield Case("abi.noncanonicalAddress", a, "invalid", tail="095ea7b3" + word(2**160) + word(1))
    # Вызовы из адреса 0 проверяются через eth_call, без подписанной транзакции.
    yield Case("call.invalidSender", ZERO, "transfer", (a, 1))
    yield Case("call.invalidApprover", ZERO, "approve", (b, 1))
    yield Case("call.invalidSpender", ZERO, "transferFrom", (a, b, 0))
    yield Case("call.insufficientAllowance", ZERO, "transferFrom", (a, b, 1))


def signature(entry):
    return entry["name"] + "(" + ",".join(x["type"] for x in entry["inputs"]) + ")"


class Model:
    def __init__(self, cfg, accounts, contract, hashes):
        self.cfg = cfg
        self.contract = contract
        self.hashes = hashes
        self.supply = int(cfg["supply"])
        addresses = accounts + [ZERO]
        self.balances = {a: 0 for a in addresses}
        self.balances[accounts[0]] = self.supply
        self.allowances = {p: 0 for p in product(addresses, repeat=2)}

    def snapshot(self):
        assert sum(self.balances.values()) == self.supply
        assert self.balances[ZERO] == 0
        assert all(0 <= x <= MAX for x in (*self.balances.values(), *self.allowances.values()))
        return {"totalSupply": str(self.supply),
                "balances": {a: str(n) for a, n in self.balances.items()},
                "allowances": [{"owner": a, "spender": b, "value": str(n)}
                               for (a, b), n in self.allowances.items() if n]}

    def event(self, name, a, b, n):
        return {"address": self.contract, "topics": [self.hashes[name], "0x" + word(a), "0x" + word(b)],
                "data": "0x" + word(n)}

    def error(self, name, *args):
        if name == "InsufficientBalance" and not self.cfg["typedBalance"]:
            return False, "0x", []
        return False, self.hashes["ERC20" + name][:10] + "".join(map(word, args)), []

    def step(self, case):
        method, caller, args = case.method, case.sender, case.args
        if method == "invalid" or case.value:
            return False, "0x", []
        if method in ("name", "symbol"):
            return True, encoded_string(self.cfg[method]), []
        if method in ("decimals", "totalSupply", "allowance", "balanceOf"):
            if method == "allowance":
                value = self.allowances[args]
            elif method == "balanceOf":
                value = self.balances[args[0]]
            else:
                value = self.supply if method == "totalSupply" else self.cfg["decimals"]
            return True, "0x" + word(value), []
        if method == "approve":
            spender, n = args
            if caller == ZERO:
                return self.error("InvalidApprover", ZERO)
            if spender == ZERO:
                return self.error("InvalidSpender", ZERO)
            self.allowances[caller, spender] = n
            return True, "0x" + word(1), [self.event("Approval", caller, spender, n)]

        assert method in ("transfer", "transferFrom")
        delegated = method == "transferFrom"
        source, target, n = args if delegated else (caller, *args)
        limit = self.allowances[source, caller]
        if delegated and limit != MAX:
            if limit < n:
                return self.error("InsufficientAllowance", caller, limit, n)
            if source == ZERO:
                return self.error("InvalidApprover", ZERO)
            if caller == ZERO:
                return self.error("InvalidSpender", ZERO)
        if source == ZERO:
            return self.error("InvalidSender", ZERO)
        if target == ZERO:
            return self.error("InvalidReceiver", ZERO)
        if self.balances[source] < n:
            return self.error("InsufficientBalance", source, self.balances[source], n)

        if delegated and limit != MAX:
            self.allowances[source, caller] = limit - n
        self.balances = {addr: previous + n * ((addr == target) - (addr == source))
                         for addr, previous in self.balances.items()}
        return True, "0x" + word(1), [self.event("Transfer", source, target, n)]


def validation(accounts, supply, abi, selectors):
    """Отдельная последовательность с нового снимка. В поиске оптимизаций не используется."""
    a, b, c = accounts
    yield Case("approve.belowInfinity", a, "approve", (b, MAX - 1))
    yield Case("transferFrom.allowanceBoundary", b, "transferFrom", (a, c, MAX))
    yield Case("transferFrom.fullSupply", b, "transferFrom", (a, c, supply))
    yield Case("transferFrom.emptySource", b, "transferFrom", (a, c, 1))
    yield Case("allowance.decremented", a, "allowance", (a, b))
    yield Case("approve.max", c, "approve", (b, MAX))
    yield Case("transferFrom.infiniteFullSupply", b, "transferFrom", (c, a, supply))
    yield Case("allowance.unchanged", c, "allowance", (c, b))
    yield Case("transfer.whole", a, "transfer", (b, supply))
    yield Case("transfer.restore", b, "transfer", (a, supply))

    for entry in abi:
        if entry["type"] != "function":
            continue
        name = entry["name"]
        args = [b if arg["type"] == "address" else 1 for arg in entry["inputs"]]
        full = selectors[name] + "".join(map(word, args))
        yield Case("short." + name, a, "invalid", tail=full[:-2])
        yield Case("value." + name, a, "invalid", tail=full, value=1)
        for i, arg in enumerate(entry["inputs"]):
            if arg["type"] == "address":
                dirty = args.copy()
                dirty[i] = 2**160 + int(b, 16)
                yield Case(f"address.{name}.{i}", a, "invalid",
                           tail=selectors[name] + "".join(map(word, dirty)))
