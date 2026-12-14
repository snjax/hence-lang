// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract ProRata {
    function net(uint256 x, uint256 y) external pure returns (uint256) {
        unchecked {
            // Split before multiplying to preserve all inputs, even max uint256.
            return (x / 1000) * 997 + (x % 1000) * 997 / 1000 + y / 1000;
        }
    }
}
