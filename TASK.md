# Hence release requirements

Developers specify state, invariants and transitions in a declarative language. The engine compiles the specification into optimized bytecode and checks it automatically. Certificates must cover creation and runtime bytes, including the ABI, errors, events and external interactions.

The [alpha.3 engineering notes](ALPHA.3.md) record the release scope, verification procedure and remaining work. The [proposed beta plan](BETA.md) maps these requirements to milestones and acceptance tests.

Follow the [beta.3 release notes](BETA.3.md) for the compiler changes, verification scope, reproduction commands and verification limits.

## Alpha release requirements

These requirements apply to alpha.3. The [trust modes](docs/trust.md) describe which dependencies each verification run uses.

- Spend at least 80% of the work on the compiler and automated prover. Limit manual proofs to 20% and use them only for diagnosis. Once the cause is known, add a regression test and fix the general mechanism.
- Allow cvc5 and Z3 in the trusted computing base. Lean may accept facts established by those solvers without reconstructing their proofs in the kernel. To prove a goal by refutation, require an `unsat` result for the premises together with the negated goal. An `unknown` result, timeout or error establishes nothing.
- Allow native Lean computation, including `native_decide`, to speed up checks.
- Report the trusted components and assumptions actually used. Full verification of the bytecode remains a requirement.
- Defer minimizing the trusted computing base and reconstructing solver proofs in the kernel until **after the first release**.

## Release criteria

Test the engine on fresh contracts and DSL changes without contract-specific proofs. Compare deployment and call gas with solc, Solar and Lithe. Test external contracts using the ABI alone, explicit behavioral assumptions and verified bytecode. Cover inline and separately deployed libraries, upgrades with proven migrations and protection against observing intermediate states. Specify permitted reentrancy explicitly. Assess maturity through complete verification of several major DeFi protocols.
