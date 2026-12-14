// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Surcharge {
    function due(uint256 amount, uint256 extra) external pure returns (uint256 result) {
        unchecked { result = amount + extra / 100; }
        if (result < amount) revert();
    }
}
