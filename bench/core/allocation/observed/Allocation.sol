// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Allocation {
    uint256 public available = 10000;

    function allocate(uint256 amount, uint256 fee) external {
        uint256 both = amount | fee;
        if (both == 0) {
            assembly ("memory-safe") { tstore(0, 0) }
            return;
        }
        require(both >> 14 == 0);
        unchecked {
            uint256 total = amount + fee;
            uint256 left = available;
            require(total <= left);
            available = left - total;
        }
    }
}
