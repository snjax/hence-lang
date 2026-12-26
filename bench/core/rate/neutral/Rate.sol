// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Rate {
    uint256 private pair = 1 << 112;

    function price() external view returns (uint256) {
        uint256 z = pair;
        return uint112(z) / (z >> 112);
    }

    function add(uint256 amount, uint256 count) external {
        if ((amount | count) == 0) {
            // Preserve the exceptional halt in a static frame.
            assembly ("memory-safe") { tstore(0, 0) }
            return;
        }
        unchecked {
            uint256 z = pair;
            uint256 b = uint112(z);
            uint256 u = z >> 112;
            require(amount <= type(uint112).max - b && count <= type(uint112).max - u);
            pair = (b + amount) | ((u + count) << 112);
        }
    }
}
