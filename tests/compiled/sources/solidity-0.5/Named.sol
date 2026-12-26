// SPDX-License-Identifier: MIT
pragma solidity >=0.5.0 <0.8.0;

/// Two texts in the storage that the constructor writes, one short and one long. ERC-20 tokens keep their names like this.
contract Named {
    string public name = "Wrapped Ether";
    string public motto;
    address public maker;

    constructor() public {
        motto = "One ether in, one token out, at any time";
        maker = msg.sender;
    }
}
