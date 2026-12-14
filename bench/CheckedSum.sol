// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract CheckedSum {
    uint256 private total;
    function read() external view returns (uint256) { return total; }

    function update(uint256 y) external returns (uint256 n) {
        uint256 x = total;
        unchecked { n = x + y; }
        if (n < x) revert();
        total = n;
    }
}
