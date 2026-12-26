"""A report of scripts/core.py for the tests that play its driver.

They all take the shape from here. core_suite.check_package says what a report has to state, and
scripts/test_core_trust.py compares the fields with those of a real one. A contract with a library has the field `libraries` as well."""
from hashlib import sha256


def entry(signature, gas, calls=0, reverts=(), **more):
    """What the report says about one method. Nothing is said about a call of the constructor."""
    return dict(signature=signature, gas=gas, calls=calls, reverts=list(reverts),
                **({} if signature == "constructor" else {"example": None})) | more


def report(source, creation, runtime, limit, constructor, methods, **more):
    digest = lambda data: sha256(data).hexdigest()
    return dict(
        schema="hence.core.report.v1", status="verified", theorem="Package.verified", histories="foreign code at any point",
        sourceSha256=digest(source), creationSha256=digest(creation), runtimeSha256=digest(runtime), blockGasLimit=limit, clock=None,
        moments=[], upgradeable=None, upgrade=None, constructor=constructor, creations="with the standard encoding",
        example=dict(arguments=[], value=0, time=0, sender=1), methods=methods, uncalled="No call was tried." if methods else None,
        idle=0, idleAfterUpgrade=None, storage=dict(queries="q", bound="q^2 / 2^161"), computed=[], unobserved=[], callees=[], deployment=[], premises=[], readings=[], unseen=[], axioms=["propext"],
        native=[], solvers=[], tactics="interpreted") | more
