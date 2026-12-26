// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Average {
    uint256 private price;

    function push(uint256 x) external {
        price = mean(price, x);
    }

    function mean(uint256 a, uint256 b) public pure returns (uint256) {
        unchecked { return (a & b) + ((a ^ b) >> 1); }
    }
}
