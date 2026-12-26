// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface Coin {
    function pull(address from, uint256 value) external;
}

// A vault often relies on the total of its token and does not check its own sums. Such a sum wraps around, also when the
// token calls back. The draft writes it as a plain addition, and the comparison has to notice what that leaves out.
contract Wrap {
    Coin public immutable coin;
    uint256 public total;
    mapping(address => uint256) public shares;

    constructor(Coin coin_) {
        coin = coin_;
    }

    function join(uint256 value) external {
        coin.pull(msg.sender, value);
        unchecked {
            shares[msg.sender] += value;
            total += value;
        }
    }
}
