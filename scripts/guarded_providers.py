"""Build the provider side of the gated proxy's symbolic journal certificate."""
from dataclasses import dataclass
from functools import reduce

from fixed_project_replay import role_evidence


NETWORK = "ProjectReplay.ProjectNetwork"
SYMBOLIC = "ProjectReplay.ProjectSymbolic"


@dataclass(frozen=True)
class Provider:
    """One certified image, possibly deployed in several roles."""
    i: int
    v: str
    name: str
    mode: str

    @property
    def methods(self):
        return f"_root_.{self.name}.methods"

    @property
    def _bound(self):
        return tuple(f"{key}{self.i}" for key in ("plan", "router", "groups", "rd", "wr"))

    @property
    def binders(self):
        return " ".join(self._bound)

    @property
    def witnesses(self):
        return tuple(f"{self.v}.{key}" for key in ("creationPlan", "router", "groups", "pairReadIds", "pairWriteIds"))

    def args(self, *, concrete=False):
        """The public existential or its witnesses after refine and the safe_eq rewrite."""
        plan, router, groups, reads, writes = self.witnesses if concrete else self._bound
        safe = "Safe" if concrete else "condition"
        return (f"EarlierPeers.creation{self.i} EarlierPeers.runtime{self.i} {plan} _root_.{self.name}.init "
                f"{self.v}.slots {self.v}.pairBase {self.v}.{safe} {router} {self.v}.events {self.methods} "
                f"{groups} {reads} {writes}{self.mode}")


@dataclass(frozen=True)
class Proofs:
    model: str
    concrete_model: str
    rule: str
    result: str
    domains: str
    resolve: str

    def combine(self, other):
        # Keep the public and instantiated model trees aligned for repeated roles.
        def pair(op, left, right):
            return f"({op} {left}\n          {right})"

        return Proofs(
            pair(f"{NETWORK}.combine", self.model, other.model),
            pair(f"{NETWORK}.combine", self.concrete_model, other.concrete_model),
            pair(f"{NETWORK}.Applies.both", self.rule, other.rule),
            pair(f"{NETWORK}.combine", self.result, other.result),
            pair(f"{SYMBOLIC}.merge", self.domains, other.domains),
            pair(f"{SYMBOLIC}.both", self.resolve, other.resolve))


def proofs(providers, peers, images, txs, records, *, network=None):
    """One projection per token deployment. Implementation CREATEs are in records only."""
    # Pin the image list before Lean checks the lookup proof by reflexivity.
    scope = ""
    if network is not None:
        peers_expr, init, runtime = network
        scope = f"(peers := {peers_expr}) (init := {init}) (rt := {runtime}) "

    def role(pos, i, deploy):
        p = providers[i]
        if p.i != i:
            raise ValueError(f"provider {p.i} does not match image index {i}")
        address = f"{deploy}.addr"
        member, policy = role_evidence(pos, i, p.mode)
        active = f"({SYMBOLIC}.active valid rolesMatch {member})"
        params = f"{images} {txs} {i} {address}"
        return Proofs(
            f"({NETWORK}.provider {params} {p.args()})",
            f"({NETWORK}.provider {params} {p.args(concrete=True)})",
            f"({NETWORK}.providerRule {scope}(i := {i}) (x := {address}) {p.v}.certified "
            f"{policy} leaf{i} (by rfl) {member} {active})",
            f"({NETWORK}.providerResult {params} {p.args()})",
            f"({SYMBOLIC}.providerDomain {address} {p.methods} rd{i} wr{i})",
            f"({SYMBOLIC}.providerKeys (ps := {records}) (c := rootDeploy))")

    if not peers:
        raise ValueError("the proxy provider certificate requires at least one token role")
    return reduce(Proofs.combine, (role(pos, i, deploy) for pos, (i, deploy) in enumerate(peers)))
