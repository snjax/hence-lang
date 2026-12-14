// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Div {
    function div(uint256 x, uint256 y) external pure returns (uint256) {
        if (y == 0) revert();
        return x / y;
    }
}
