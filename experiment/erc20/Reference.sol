// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

import {ERC20} from "./vendor/OpenZeppelin/contracts/token/ERC20/ERC20.sol";
import {Params} from "./Params.sol";

contract Reference is ERC20 {
    constructor() ERC20(Params.NAME, Params.SYMBOL) {
        _mint(msg.sender, Params.SUPPLY);
    }

    function decimals() public view override returns (uint8) {
        return Params.DECIMALS;
    }
}
