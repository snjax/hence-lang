// SPDX-License-Identifier: MIT
pragma solidity ^0.8.4;

interface Coin {
    function transfer(address to, uint256 n) external returns (bool);
    function balanceOf(address who) external view returns (uint256);
}

/// Another contract is asked first without a change, then paid, and asked again. Only the first question lets nobody in.
/// What is read between the two later calls is still right behind the second one, because nobody can write meanwhile.
contract Later {
    Coin public immutable coin;
    uint256 public left;
    uint256 public cap;

    constructor(Coin c, uint256 most) { coin = c; cap = most; }

    function pay(address to, uint256 n) external {
        uint256 before = coin.balanceOf(address(this));
        require(n <= before, "too much");
        require(coin.transfer(to, n), "transfer");
        uint256 most = cap;
        uint256 rest = coin.balanceOf(address(this));
        require(rest <= most, "cap");
        left = rest;
        cap = most - rest;
    }
}
