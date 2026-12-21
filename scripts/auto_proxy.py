"""Link the Auto storage migration into the admin arm of the two-image relay.

Both implementation runtimes are unchanged. The emitted code is runtime
for an initialized proxy, with no constructor or installation transaction.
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


def runtime(addresses, body):
    validate(addresses)
    if not body.endswith(b"\x00"):
        raise ValueError("expected a complete local migration")
    code = prefix(*addresses) + body[:-1] + COMMIT
    if len(code) > 24576:
        raise ValueError("migration proxy exceeds the runtime size limit")
    return code


def local(addresses, code):
    validate(addresses)
    if (len(code) > 24576 or len(code) <= ENTRY + len(COMMIT)
            or code[:ENTRY] != prefix(*addresses) or not code.endswith(COMMIT)):
        raise ValueError("invalid migration proxy, guard, addresses or version commit")
    return code[ENTRY:-len(COMMIT)] + b"\x00"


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
