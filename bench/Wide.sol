// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Wide {
    function value(uint256 x, uint256 y) external pure returns (uint256) {
        unchecked {
            uint256 q = x / 1e18;
            uint256 head = q * y;
            if (y != 0 && head / y != q) revert();
            uint256 r = x % 1e18;
            uint256 tail = r * (y / 1e18) + (r * (y % 1e18)) / 1e18;
            uint256 z = head + tail;
            if (z < head) revert();
            return z;
        }
    }
}
