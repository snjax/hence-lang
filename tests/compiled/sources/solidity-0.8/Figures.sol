// SPDX-License-Identifier: MIT
pragma solidity ^0.8.4;

/// Signed numbers, shifts, powers and the two operations modulo a number.
contract Figures {
    int256 public total;
    int64 public small;

    function move(int256 by) external {
        total += by;
    }

    function set(int64 x) external {
        small = x;
    }

    function grow(int64 by) external {
        small += by;
    }

    function half(int256 x) external pure returns (int256) {
        return x / 2;
    }

    function rest(int256 a, int256 b) external pure returns (int256) {
        return a % b;
    }

    function down(int256 x, uint256 n) external pure returns (int256) {
        return x >> n;
    }

    function least(int256 a, int256 b) external pure returns (int256) {
        return a < b ? a : b;
    }

    function cube(uint256 x) external pure returns (uint256) {
        return x ** 3;
    }

    function tenTo(uint256 n) external pure returns (uint256) {
        return 10 ** n;
    }

    function sumMod(uint256 a, uint256 b, uint256 m) external pure returns (uint256) {
        return addmod(a, b, m);
    }

    function productMod(uint256 a, uint256 b, uint256 m) external pure returns (uint256) {
        return mulmod(a, b, m);
    }
}
