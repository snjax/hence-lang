// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Sub {
    function sub(uint256 x, uint256 y) external pure returns (uint256) {
        if (x < y) revert();
        unchecked { return x - y; }
    }
}
