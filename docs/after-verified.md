# After Verified

`hence build` has written a package. This page deploys it, calls it from a test, and shows how somebody else finds out whether the contract at an address is the verified one. It ends with a [list for the day before real money](#before-real-money).

You need [Foundry](https://getfoundry.sh). It brings `cast` for single transactions, `forge` for tests and scripts, and `anvil`, a chain that exists only on your machine. **All commands on this page talk to `anvil` only.**

## A package to deploy

The example is [Split](../examples/books/Split.hence). Ether that arrives there belongs to three partners. Its constructor takes their addresses and their parts:

```sh
hence examples
hence build examples/books/Split.hence Split
```

You need two files of the [package](cli.md#the-files-of-a-package) now. `creation.hex` is the code that you deploy, and `abi.json` tells other programs which methods there are. Keep the whole folder: others need it to check the contract.

## Deploy with cast

Start the local chain in a second terminal:

```sh unrun
anvil
```

<!-- sh: port=$((20000 + RANDOM % 20000)); anvil --silent --port $port > /dev/null 2>&1 & chain=$!; trap 'kill $chain' EXIT -->
Its accounts have ether for tests, and `anvil` signs for them. So this needs no key:

```sh
export ETH_RPC_URL=http://127.0.0.1:8545
me=0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266
```

<!-- sh: export ETH_RPC_URL=http://127.0.0.1:$port; for i in $(seq 50); do cast chain-id > /dev/null 2>&1 && break; sleep 0.2; done; cast chain-id -->
The arguments of the constructor stand behind the code. `cast` puts them there if you give it their types, which `abi.json` has under `constructor`:

```sh
partners=[0x70997970C51812dc3A010C7d01b50e0d17dc79C8,0x3C44CdDdB6a900fa2b585dd299e03d12FA4293BC,0x90F79bf6EB2c4f870365E785982E1f101E93b906]
tx=$(cast send --async --from $me --unlocked \
  --create "$(cat Split/creation.hex)" "constructor(address[3],uint256[3])" "$partners" "[1,1,2]")
at=$(cast receipt $tx contractAddress)
```

`$at` is the address of the contract. **Keep the hash in `$tx` as well.** With it everybody can [check the contract](#is-it-the-verified-contract).

* **All options stand in front of `--create`.** Behind it `cast` takes only the code, the types and the values.
* **A constructor without arguments** needs only the code.
* **Ether for the constructor** goes with `--value 1ether`, also in front of `--create`. A constructor that is not [`payable`](reference/state.md#constructor) refuses it.
* **If the constructor refuses,** `cast` says `execution reverted`, with the text of the `require` if there is one, and sends nothing. The report of `build` shows under `Creation` one set of arguments that it accepts.

Now use the contract. Somebody pays 1,000 wei, and the third partner has half of the parts:

```sh
cast send --async --from $me --unlocked --value 1000 $at
cast send --async --from $me --unlocked $at "pay(uint256)" 2
cast call $at "taken(uint256)(uint256)" 2
```

```text output
500
```

A member of an `enum` travels as its number, counted from 0, so the third partner is 2.

## Deploy with a script

For more than one transaction, or to repeat a deployment, write a script. `forge` works in a project, so make one and copy the package into it:

```sh unrun
forge init shop
cp -r Split shop/
cd shop
```

A script may read files only where `foundry.toml` allows it. Add this line:

```toml
fs_permissions = [{ access = "read", path = "./Split" }]
```

`forge` cannot compile a `.hence` file, and it doesn't have to. The script takes the code from the package, in `script/Split.s.sol`:

```solidity
// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.20;

import {Script} from "forge-std/Script.sol";

contract DeploySplit is Script {
    function run(address[3] calldata partners, uint256[3] calldata parts) external returns (address made) {
        bytes memory code = bytes.concat(
            vm.parseBytes(vm.readLine("Split/creation.hex")),
            abi.encode(partners, parts)
        );
        vm.startBroadcast();
        assembly { made := create(0, add(code, 32), mload(code)) }
        vm.stopBroadcast();
        require(made != address(0), "the constructor refused");
    }
}
```

The first argument of `create` is the ether for the constructor, in wei. Without `--broadcast` the script only tries the deployment and sends nothing:

```sh unrun
forge script script/Split.s.sol --sig "run(address[3],uint256[3])" "$partners" "[1,1,2]" \
  --rpc-url $ETH_RPC_URL --sender $me --unlocked --broadcast
```

The hash of the transaction is in `broadcast/Split.s.sol/31337/run-latest.json`. The number is the id of the chain, here that of `anvil`.

## Test it in Foundry

The proof already covers every call of the contract. What it doesn't know is whether the source says what you mean, whether you pass the right arguments, and how your other contracts, your token and your website use it. Test that, with numbers that you have worked out yourself.

`cast` writes an interface for Solidity from `abi.json`:

```sh unrun
cast interface Split/abi.json --name ISplit --output src/ISplit.sol
```

The test in `test/Split.t.sol` deploys the bytes of the package, not a copy written in Solidity:

```solidity
// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.20;

import {Test} from "forge-std/Test.sol";
import {ISplit} from "../src/ISplit.sol";

contract SplitTest is Test {
    ISplit split;
    address[3] partners = [address(0xA1), address(0xA2), address(0xA3)];

    function deploy(bytes memory arguments) internal returns (address made) {
        bytes memory code = bytes.concat(vm.parseBytes(vm.readLine("Split/creation.hex")), arguments);
        assembly { made := create(0, add(code, 32), mload(code)) }
    }

    function setUp() public {
        address made = deploy(abi.encode(partners, [uint256(1), 1, 2]));
        assertTrue(made != address(0), "the constructor refused");
        split = ISplit(payable(made));
    }

    function testFuzz_thirdPartnerGetsHalf(uint96 income) public {
        vm.assume(income >= 4);
        vm.deal(address(this), income);
        (bool ok,) = address(split).call{value: income}("");
        assertTrue(ok);
        split.pay(2);
        assertEq(partners[2].balance, uint256(income) / 2);
        vm.expectRevert("nothing yet");
        split.pay(2);
    }
}
```

```sh unrun
forge test
```

The rest of this page works in the first folder again:

```sh unrun
cd ..
```

## Is it the verified contract?

A friend wants to pay into your contract. You send three things: the source, the package and the hash of the transaction that created the contract. The friend doesn't have to trust any of them, but should ask a node of their own choice: the second and the third check believe what `ETH_RPC_URL` answers.

**1. Is the package right?** The friend reads the source, keeps an own copy of it, and verifies the package against this copy:

```sh
hence verify examples/books/Split.hence Split --json > report.json
```

**2. Was the contract created from this package?** The transaction has to begin with the bytes of `creation.hex`, and it has to have succeeded. The arguments are what stands behind the code:

```sh
code=$(cat Split/creation.hex)
input=$(cast tx $tx input)
case $input in
  "$code"*) echo "created from this package" ;;
  *) echo "NOT FROM THIS PACKAGE" ;;
esac
case $(cast receipt $tx status) in
  true|1*) echo "and the creation succeeded" ;;
  *) echo "THE CREATION FAILED" ;;
esac
cast receipt $tx contractAddress
cast decode-abi "f()(address[3],uint256[3])" 0x${input#"$code"}
```

```text output
created from this package
and the creation succeeded
…
[0x70997970C51812dc3A010C7d01b50e0d17dc79C8, 0x3C44CdDdB6a900fa2b585dd299e03d12FA4293BC, 0x90F79bf6EB2c4f870365E785982E1f101E93b906]
[1, 1, 2]
```

The address in between has to be the one that you were given, and the arguments have to be what you were told. If the creation failed, `cast` shows an address all the same, but nothing stands there, and ether that you send to it is lost. **This is the check that counts.** The theorem speaks about contracts that were created with exactly this code. Other creation code can install the same runtime code together with books that are wrong from the start.

If you only have the address, a block explorer shows the transaction that created it. If another contract created it, that transaction doesn't begin with this code, and this check says nothing.

**3. Is this code at the address?** What stands there is `runtime.hex` with one difference: a field that only the constructor sets can stand in the code itself. The file has zeros there. The report lists these places under `engraved`, so compare all other bytes, and read the fields:

```sh
python3 - $(cast code $at) <<'END'
import json, sys
chain = bytearray.fromhex(sys.argv[1][2:])
code = bytes.fromhex(open("Split/runtime.hex").read()[2:])
for place in json.load(open("report.json")).get("engraved", {}).get("places", []):
    if place["contract"] == "Split":
        begin, end = place["start"], place["start"] + place["length"]
        print(place["field"], *place.get("keys", []), chain[begin:end].hex())
        chain[begin:end] = bytes(end - begin)
print("the code of this package" if chain == code else "OTHER CODE")
END
```

This cannot replace the second check, for the reason given there. It shows that you have the right address and that an ordinary account doesn't only [delegate](https://eips.ethereum.org/EIPS/eip-7702) to such code.

**If the source says `upgradeable by`, ask also which version answers.** The code at the address stays the same after an upgrade, but one storage slot tells it:

```sh
cast storage $at 0x000000000000000000000001ffffffffffffffffffffffffffffffffffffffff
```

Zero means that the first version answers. Otherwise the last 40 digits are the address of the code that answers now, and this code needs the second check too, with its own package. Zero doesn't show that there never was an upgrade: whoever may upgrade can install code that clears the slot again. To find an upgrade in the past, look for calls of the method that upgrades. Its name is `upgradeTo`, unless the `abi` section gives it another one, and the report shows it under `upgradeable`. Look among the transactions of the contract, and also among the calls that other contracts have made to it. Only a trace shows those.

## Contracts that belong together

* **A library.** With `hence build --library ADDRESS` a part of the code moves to a second contract, which has to stand at this address. Its package is in the folder `library`. See [below](#deploy-a-library).
* **A `certified` endpoint.** Deploy the other contract first, with the creation code of its own package, and pass its address. The second check above is needed for both, see [Calls](reference/calls.md).
* **An upgrade.** Deploy the second package like any other, and read [Build and deploy](reference/upgrades.md#build-and-deploy) before you let the first contract change to it.

### Deploy a library

The code of the contract names the address of its library, so the address has to be known before the build. An account gives its contracts addresses that follow from the number of its transactions so far. So ask for the next address, build, and let the library be the very next transaction of this account:

```sh
library=$(cast compute-address $me | grep -o '0x.*')
hence build examples/core/Pot.hence Pot --library $library
cast send --async --from $me --unlocked --create "$(cat Pot/library/creation.hex)"
```

If another transaction came in between, the library now stands somewhere else, and you have to build again. So look before you go on:

```sh
if [ "$(cast code $library)" = "$(cat Pot/library/runtime.hex)" ]
then echo "the library stands at its address"
else echo "NO LIBRARY THERE"
fi
```

```text output
the library stands at its address
```

Then deploy `Pot/creation.hex` as above. If the contract is there first, nothing wrong can happen: the methods that need the library revert until it is there. A friend makes this comparison too, with the address that the report shows under `libraries`.

## Before real money

**Hence is a beta without an independent audit.** The proof removes one kind of mistake, namely bytecode that does something else than the source. The list below is about the others.

1. **Read the source again, above all the lines that no rule guards.** [Good specifications](specifications.md#look-for-lines-that-no-rule-guards) shows how to find them. Who may do something, and until when, is almost always such a line.
2. **Read the report to its end.** `To check before you rely on it` names what the theorem assumes about your deployment, and the gas bounds say what a call can cost. [What you have to trust](trust.md) explains the rest.
3. **Let somebody else verify it,** on another machine and from their own copy of the source.
4. **Have the contract audited.** A contract that holds real assets needs that, also with a certificate. An audit asks what no proof here asks: whether the source is what you want, and whether the contract fits everything around it.
5. **Ask who has power afterwards.** Whoever stands behind `upgradeable by` can replace everything that was proved. And a constructor that stores `caller` gives the role to the account that deploys. So deploy from the account that shall have the role, or hand it over before money comes.
6. **Look at your chain.** The proof knows the rules and the gas prices of the upgrade Cancun. Ethereum has been upgraded since then, and other chains differ, see [What you have to trust](trust.md).
7. **Deploy to a test network first,** with the same script and the same arguments. Then do the second check on the result.
8. **Never write a key into a command or a script.** `cast wallet import NAME --interactive` stores it encrypted. Then `--account NAME` takes the place of `--from $me --unlocked`, and `cast` asks for the password. For much money use a hardware wallet, with `--ledger` or `--trezor`.
9. **Check the real deployment before anybody pays,** the arguments too. A wrong address in the constructor cannot be changed afterwards, unless the source has a method for it.
10. **Publish what others need to verify it:** the source, the package, the hash of the transaction and the version of Hence. `hence --version` prints it; from a checkout, give the commit. Another version can refuse the package. If you built with `--clock` or `--block-gas-limit`, publish these too. Block explorers compile Solidity and Vyper, so they will show your contract as unverified.
11. **Begin with an amount that you can lose.**
