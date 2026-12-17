"""Build the provider side of the gated proxy's symbolic journal certificate."""
from dataclasses import dataclass
from functools import reduce

from fixed_project_replay import role_evidence


NETWORK = "ProjectReplay.ProjectNetwork"
SYMBOLIC = "ProjectReplay.ProjectSymbolic"


@dataclass(frozen=True)
class Proofs:
    model: str
    rule: str
    result: str
    domains: str
    resolve: str

    def combine(self, other):
        # Keep all five trees aligned, including roles sharing one bytecode image.
        return Proofs(
            f"({NETWORK}.combine {self.model}\n          {other.model})",
            f"({NETWORK}.Applies.both {self.rule}\n          {other.rule})",
            f"({NETWORK}.combine {self.result}\n          {other.result})",
            f"({SYMBOLIC}.merge {self.domains}\n          {other.domains})",
            f"({SYMBOLIC}.both {self.resolve}\n          {other.resolve})")


def proofs(providers, peers, images, txs, records):
    """One projection per token deployment. Implementation CREATEs are in records only."""
    def role(pos, i, deploy):
        v, args, mode, methods = providers[i]
        address = f"{deploy}.addr"
        member, policy = role_evidence(pos, i, mode)
        active = f"({SYMBOLIC}.active valid rolesMatch {member})"
        params = f"{images} {txs} {i} {address} {args}"
        return Proofs(
            f"({NETWORK}.provider {params})",
            f"({NETWORK}.providerRule (i := {i}) (x := {address}) {v}.certified "
            f"{policy} leaf{i} (by rfl) {member} {active})",
            f"({NETWORK}.providerResult {params})",
            f"({SYMBOLIC}.providerDomain {address} {methods} rd{i} wr{i})",
            f"({SYMBOLIC}.providerKeys (ps := {records}) (c := rootDeploy))")

    if not peers:
        raise ValueError("the proxy provider certificate requires at least one token role")
    return reduce(Proofs.combine, (role(pos, i, deploy) for pos, (i, deploy) in enumerate(peers)))
