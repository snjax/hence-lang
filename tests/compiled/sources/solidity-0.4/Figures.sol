// SPDX-License-Identifier: MIT
pragma solidity ^0.4.24;

/// This compiler rounds a shift of a negative number to the right towards zero, later ones downwards.
/// Signed numbers, shifts, powers and the two operations modulo a number.
contract Figures {
    int256 public total;
    int64 public small;

    function move(int256 by) external {
        int256 sum = total + by;
        require((by >= 0) == (sum >= total), "overflow");
        total = sum;
    }

    function set(int64 x) external {
        small = x;
    }

    function grow(int64 by) external {
        int256 sum = int256(small) + by;
        require(sum >= -2 ** 63 && sum < 2 ** 63, "overflow");
        small = int64(sum);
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
        return times(times(x, x), x);
    }

    function tenTo(uint256 n) external pure returns (uint256) {
        require(n <= 77, "overflow");
        return uint256(10) ** n;
    }

    function sumMod(uint256 a, uint256 b, uint256 m) external pure returns (uint256) {
        return addmod(a, b, m);
    }

    function productMod(uint256 a, uint256 b, uint256 m) external pure returns (uint256) {
        return mulmod(a, b, m);
    }

    function times(uint256 a, uint256 b) internal pure returns (uint256 c) {
        c = a * b;
        require(a == 0 || c / a == b, "overflow");
    }
}
