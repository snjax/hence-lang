// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface Coin {
    function balanceOf(address) external view returns (uint256);
}

// The address of the token stands in the code and is used for nothing but calls. solc passes on the reason of the token.
contract Held {
    Coin public immutable coin;

    constructor(Coin coin_) {
        coin = coin_;
    }

    function held(address who) external view returns (uint256) {
        return coin.balanceOf(who);
    }

    function seen(address who) external returns (uint256) {
        return coin.balanceOf(who);
    }
}
