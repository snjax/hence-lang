// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Weighted {
    function blend(uint256 x, uint256 y) external pure returns (uint256) {
        unchecked { return (x / 4) * 3 + y / 4; }
    }
}
