// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Mul {
    function mul(uint256 x, uint256 y) external pure returns (uint256 z) {
        unchecked { z = x * y; }
        if (x != 0 && z / x != y) revert();
    }
}
