// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Join {
    uint256 constant CAP = (1 << 60) - 1;
    uint256 private triple = 100 | (150 << 60) | (100 << 120);

    function reserveX() external view returns (uint256) { return triple & CAP; }
    function reserveY() external view returns (uint256) { return (triple >> 60) & CAP; }
    function totalShares() external view returns (uint256) { return triple >> 120; }

    function mint(uint256 dx, uint256 m) external {
        if ((dx | m) == 0) {
            // Preserve the exceptional halt in a static frame.
            assembly ("memory-safe") { tstore(0, 0) }
            return;
        }
        unchecked {
            uint256 z = triple;
            uint256 x = z & CAP;
            uint256 y = (z >> 60) & CAP;
            uint256 s = z >> 120;
            require(dx <= CAP - x && m <= CAP - s && dx * s <= x * m);
            y = (x * y * (s + m) * (s + m) - 1) / ((x + dx) * s * s) + 1;
            require(y <= CAP);
            triple = (x + dx) | (y << 60) | ((s + m) << 120);
        }
    }
}
