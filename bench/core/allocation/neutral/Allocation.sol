// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Allocation {
    uint256 private pair = 10000;

    function available() external view returns (uint256) { return uint16(pair); }

    function allocate(uint256 amount, uint256 fee) external {
        if ((amount | fee) == 0) {
            // Preserve the exceptional halt in a static frame.
            assembly ("memory-safe") { tstore(0, 0) }
            return;
        }
        unchecked {
            uint256 z = pair;
            uint256 free = uint16(z);
            require(amount <= free && fee <= free - amount);
            pair = z - amount - fee + (amount << 16);
        }
    }
}
