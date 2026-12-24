# Troubleshooting

The messages below come from the [profiles of the alpha](cli.md#profiles-of-the-alpha), except for the first section. Long lines are shortened. Start with the first error, since later ones often follow from it.

## Core refuses something

```text
Rejected  source
    line 2: expected (
hence: this was done with Core, the default engine. What was made for alpha.3 needs --engine alpha.
```

The second line belongs to every source that Core cannot read. If you wrote the file for Core, correct the line that the first message names. If it was written for alpha.3, build it with `--engine alpha`, or [move it to the new language](beta.md).

| Message | Meaning |
| --- | --- |
| `Rejected  source` | The source has an error, or the package was built from a different source. Even a space counts |
| `Rejected  condition` | One condition of the proof is open. The report shows it with the method, the line and the facts that were known |
| `Rejected  gas` | No bound was proved, or a method needs more gas than a transaction can have |
| `Rejected  unrepresentable` | A number can outgrow the storage or the word that holds it. The report shows calls that lead there |
| `Rejected  unsupported` | The engine cannot compile this yet. The message says what, and the [language page](core-language.md) has the reasons |
| `Rejected  callee` | The package of another contract is missing or was refused. Pass `--callee SOURCE PACKAGE` |
| `Rejected  bytes` or `hints` | The files in the package do not belong together. Do not deploy it |
| `Rejected  layout` | It was not proved that the storage layout keeps all values apart |
| `Rejected  example` | No creation of the contract is known to succeed. Name one with `--example` |

## The source does not parse

```text
hence: The contract did not parse.
  DSL      unbound name for
  Checked  expected external checked method(...)
  ...
```

Each line is the answer of one parser. For an ordinary contract, read the `DSL` line and ignore the rest. Here the source contains a `for` loop, which the language does not have. State the result as an equation instead. `unbound name ?` means that `?` appears where no choice is allowed, for example in `let x = ?`. `unbound name >` came from writing `<>` for `!=`.

These messages have no line numbers. To find the place, remove methods until the message disappears.

## A sum may not fit

```text
error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  ...
  a + b ≥ 115792089237316195423570985008687907853269984665640564039457584007913129639936
where
 a := ↑param0
 b := ↑(s.current 0)
```

The long number is 2^256. The method adds an input to a stored value without a limit, and the total may need 257 bits. The specification has to say what happens then. If the total has a natural limit, declare it as an invariant. Otherwise add a guard.

```hence
external add(n: UInt) {
  require n <= 2^256 - 1 - total
  total += n
}
```

Write the guard with a subtraction, as above. In alpha.3 the equivalent `require total + n <= 2^256 - 1` fails with the same message.

## The specification allows two answers

```text
Ambiguous specification. Lean confirmed two valid states after allocate(0, 1) as the first call by the deployer (0x10000).
  fees = 0 or fees = 1
```

A field written with `= ?` is not determined by the invariants. Add the missing equation, or use `min ?` or `max ?` if you want the least or greatest value. See [updates](language.md#updates).

## Verification rejects the package

| Message | Meaning |
| --- | --- |
| `hence: source mismatch` | The package was built from a different source. Even a space counts. Rebuild from the source you approved. |
| `hence: proof differs from required statement` | The bytes or the proof changed after the build. Do not deploy this package. |
| `hence: Unsupported account book. expected a single sum invariant with no extra state` | A contract with a two-address relation must keep the form of [Token.hence](../examples/fixed/Token.hence) for the default profile. Try `--engine auto`, which stores the relation in another way. |

Use the same `--engine` and `--trust` options for `build` and `verify`.

## A property is not proved

```text
hence: search did not establish the property. No counterexample was verified.
```

The property may be false or too hard for the search. The values printed below the message are a hint from the arithmetic procedure. They are not a confirmed attack. Check first whether one call can break the claim. For example, `--nonincreasing total` fails on any contract that adds to `total`.

## Commands and files

| Message | What to do |
| --- | --- |
| `hence: [Errno 2] No such file or directory: 'lake'` | Install [Elan](https://lean-lang.org/install/) and add it to your PATH. |
| `hence: output already exists at ...` | `build` never overwrites. Choose a new path, or use `verify`. |
| `Lean source executes local commands. For an approved Fixed source use --engine fixed.` | A `.lean` file can run code on your machine. Read it, then pass `--engine fixed`. |
| `hence: fixed requires trusted Namespace.lean source` | The Fixed profile needs a `.lean` file. Remove `--engine fixed` for a `.hence` source. |

The first command after installation compiles Lean modules and can take several minutes.

## Report a problem

Include the output of `hence --version`, the full command, the source file and the first error. A small source that fails is more useful than a large one.
