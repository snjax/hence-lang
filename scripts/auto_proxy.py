"""Link the Auto storage migration into the admin arm of the two-image relay.

Both implementation runtimes are unchanged. The optional proxy constructor
uses the initial state of the first implementation, in the proxy's own storage.
"""
from account_proxy import Config

TAG = 2**256 - 1
ENTRY = 127
COMMIT = bytes.fromhex("60015f195500")  # PUSH1 1 PUSH0 NOT SSTORE STOP


def prefix(admin, first, second, wide=True):
    code = Config.runtime_for(admin, first, second, wide)
    if code[113:119] != COMMIT or len(code) != (123 if wide else 119):
        raise ValueError("incompatible administrative branch")
    # Reuse the existing six-byte commit window for SLOAD followed by a
    # jump over the wide typed error arm. Keep all existing PCs fixed.
    return (code[:113] + bytes.fromhex("5f1954607b56") +
            code[119:].ljust(4, b"\x00") + bytes.fromhex("5b604f57"))


def validate(addresses):
    if (len(addresses) != 3 or any(type(a) is not int or not 10 < a < 2**160 for a in addresses)
            or len(set(addresses)) != 3):
        raise ValueError("--migration-proxy requires three distinct, ordinary 160-bit addresses")


def derive(admin, sender, nonce):
    """Propose three CREATE addresses. ProxySequence checks the entire tuple."""
    if any(type(a) is not int or not 10 < a < 2**160 for a in (admin, sender)):
        raise ValueError("--migration-create expects ordinary 160-bit ADMIN and SENDER addresses")
    if type(nonce) is not int or not 0 <= nonce <= 2**64 - 4:
        raise ValueError("--migration-create needs nonce space for three transactions")
    import verify_auto
    verify_auto.dependencies("Hence.EVM.CreateAddress")
    route = Config.derive(sender, nonce, admin)
    return (admin, route.first, route.second), (sender, nonce, route.proxy)


def runtime(addresses, body):
    validate(addresses)
    if not body.endswith(b"\x00"):
        raise ValueError("expected a complete local migration")
    code = prefix(*addresses) + body[:-1] + COMMIT
    if len(code) > 24576:
        raise ValueError("migration proxy exceeds the runtime size limit")
    return code


def local(addresses, code, *, bound_image=False, layout=None):
    validate(addresses)
    # Generated proofs bind the header via Recode.Image or both bounded
    # relay and admin checks. Standalone traces must compare it here.
    entry = ENTRY if layout is None else layout.entry
    header = prefix if layout is None else layout.prefix
    if (len(code) > 24576 or len(code) < entry + len(COMMIT) or not code.endswith(COMMIT)
            or (not bound_image and code[:entry] != header(*addresses))):
        raise ValueError("invalid migration proxy, guard, addresses or version commit")
    return code[entry:-len(COMMIT)] + b"\x00"


def creation(first, code, *, layout=None):
    """Load the relay after exactly the original closed constructor assignments."""
    from auto_ast import initial_plan
    from inventory_boot import creation as compile_init
    if first.parameterized or first.contract is None:
        raise ValueError("proxy initialization needs the earlier contract and an argument-free constructor")
    plan = initial_plan(first.contract, first.slots, first.packing, first.banks)
    return compile_init(plan, first.slots, code, reject=layout.reject if layout is not None else 79)


def initialization(deploy, tactics):
    return f"""
def proxyCreation : Bytes := {list(deploy)}

theorem initializes : Migration.Boot Earlier.assignments Earlier.layout proxyCreation migrationCode :=
  Genesis.run (by {tactics.closed}) (by {tactics.closed})
"""


def isolated(name, tactics):
    return f"""
theorem isolated{name} : Migration.Isolated {name}.spec {name}.layout := by
  have outside : ¬ Allocated {name}.layout Proof.Account.Proxy.tag := by
    simp [Allocated,occupied,banks,{name}.layout,Proof.Account.Proxy.tag,modulus]
  refine ⟨outside, Migration.independent (a := {name}.spec)
    (by unfold Migration.Declared; {tactics.closed}) outside ?_, by {tactics.closed}, by {tactics.closed}⟩
  intro s e
  simp [{name}.spec,state,{name}.layout,List.lookup,Storage.State.store,Proof.Account.Proxy.tag,modulus]
"""
