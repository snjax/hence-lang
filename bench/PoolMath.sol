// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract PoolMath {
    function average(uint256 x, uint256 y) external pure returns (uint256) {
        unchecked { return (x & y) + ((x ^ y) >> 1); }
    }

    function difference(uint256 x, uint256 y) external pure returns (uint256) {
        if (x < y) revert();
        unchecked { return x - y; }
    }

    function total(uint256 x, uint256 y) external pure returns (uint256 z) {
        unchecked { z = x + y; }
        if (z < x) revert();
    }

    function ratio(uint256 x, uint256 y) external pure returns (uint256) {
        if (y == 0) revert();
        return x / y;
    }
}
