// SPDX-License-Identifier: MIT
pragma solidity >=0.5.0 <0.8.0;

/// Two numbers and nothing else: a sum, and the last number that was added to it.
contract Plain {
    uint256 public total;
    uint256 public last;

    function put(uint256 x) external returns (uint256) {
        require(x > 0, "zero");
        total = plus(total, x);
        last = x;
        return total;
    }

    function undo() external {
        total = minus(total, last);
        last = 0;
    }

    function plus(uint256 a, uint256 b) internal pure returns (uint256 c) {
        c = a + b;
        require(c >= a, "overflow");
    }

    function minus(uint256 a, uint256 b) internal pure returns (uint256) {
        require(b <= a, "underflow");
        return a - b;
    }
}
