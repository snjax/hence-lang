// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract ProductBand {
    // The old k is never read. The next product is taken before changing either reserve.
    uint256 private pair = 1_000_000 | (5_000_000 << 112);

    function reserve() external view returns (uint256) { return pair >> 112; }

    function sell(uint256 amount) external {
        if ((amount) == 0) {
            // Preserve the exceptional halt in a static frame.
            assembly ("memory-safe") { tstore(0, 0) }
            return;
        }
        unchecked {
            uint256 z = pair;
            uint256 x = uint112(z);
            require(amount <= type(uint112).max - x);
            uint256 k = x * (z >> 112);
            pair = (x + amount) | (((k - 1) / (x + amount) + 1) << 112);
        }
    }
}
