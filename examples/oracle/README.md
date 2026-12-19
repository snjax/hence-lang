# External price quotes

[Quote.hence](Quote.hence) requests `quote(uint256,uint256)` at `Market`. The public method and the import use a single signature. Success means that the external call was successful and at least 32 bytes returned. The client returns the first word. An incorrect selector, a short request sent by ETH, a call failure, a revert and a short response result in a client revert with sufficient gas. The tail of the request is cleared and cut off. The tail of the answer is ignored.

[Proportional.hence](Proportional.hence) introduces an additional hypothesis.

```text
contract Proportional {
  external view quote(x: UInt, y: UInt) via Market
  assume result = x / y
}
```

If an external contract returns a decoded word, it must match the private, rounded down. With `y = 0`, the expression is not defined, so the hypothesis excludes a successful answer with a full word. A call can always roll back. The hypothesis doesn't work in EVM. An unscrupulous source can return any number and the client will pass it on. Both programs create the same code and different Lean statements. For proven external code, see [library](../libraries/README.md).

`OracleClient.linked` outputs the answer formula from the library certificate if the method and the expression match, and in the current state, the source address is set to that code. You can call the library with any remaining gas. Correctness of value is guaranteed with success.

```sh
lake build Hence.Proof.OracleProgram Hence.DSL.Json
for label in Quote Proportional; do
  python3 scripts/oracle.py "examples/oracle/$label.hence" \
    --at 0x2222222222222222222222222222222222222222 \
    --output ".work/$label" --controls
done
```

`--check` regenerates and checks the artifacts, then compares each byte to the contents of the specified folder. `--controls` checks that the modified staging is incompatible with the proof obtained.

## Proven dependency

In [Pricing.hence](Pricing.hence), the name after `via` must match the contract name in [PoolMath.hence](../libraries/PoolMath.hence). The expression `x / y` is written only in the library. In this mode, `assume` is forbidden.

```text
contract Pricing {
  external view ratio(x: UInt, y: UInt) via PoolMath
}
```

```sh
python3 scripts/oracle.py examples/oracle/Pricing.hence \
  --library examples/libraries/PoolMath.hence \
  --sender 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266 --nonce 0 \
  --output .work/Pricing --controls
```

With `--sender`, [Program](../../Hence/Proof/OracleProgram.lean) checks addresses and two consecutive creations from specified bytes. For the initial state, you need free addresses and gas for both installations. Accounting for fee and sender nonce is performed outside the creation model. After that, any finite sequence of client and library calls is allowed. New transactions, repeated calls within a single transaction, static context and gas of each frame are taken into account. The original storage, balances, nonce and code are stored. When dividing by zero, there is no successful result.

For an already installed library, replace `--sender … --nonce 0` with `--at 0x5fbdb2315678afecb367f032d93f642f64180aa3`. [Bound](../../Hence/Proof/OracleBinding.lean) requires that an accurate runtime client and library be present in the current state. The network is not polled during the build. If an external address points to another code, the theorem does not apply. The client checks only ABI and the success of the call.

## What to Check in an Audit

- [Delivery and Refines](../../Hence/Proof/OracleABI.lean) associates the exact bytes of the source with the address, trust mode, ABI, creation, price, and execution of the client. The calculation of each child frame must be determined in the supported fragment of the machine (`Total`). In variant `abi`, the additional condition `Assumptions` is reduced to `True`.
- The [model](../../Hence/Proof/OracleRun.lean) sets the remaining gas, warm-up, failures before call, return, save observations, and revert. The frame uses the current owner's address as `msg.sender` and zero `msg.value`.
- [Properties of the result](../../Hence/Proof/OracleProperties.lean) covers state preservation and static mode of the entire call tree. The source can carry out a callback. The adapter itself does not have an intermediate variable state. In the protocol with other contracts, the consistency of their readable data must be proved separately.
- [Reproducible comparison](../../bench/results/quote/README.md) includes different response lengths, nested calls, and gas boundary values.
