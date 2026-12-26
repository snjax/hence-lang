// SPDX-License-Identifier: MIT
pragma solidity ^0.8.4;

/// Two numbers and nothing else: a sum, and the last number that was added to it.
contract Plain {
    uint256 public total;
    uint256 public last;

    function put(uint256 x) external returns (uint256) {
        require(x > 0, "zero");
        total += x;
        last = x;
        return total;
    }

    function undo() external {
        total -= last;
        last = 0;
    }
}
