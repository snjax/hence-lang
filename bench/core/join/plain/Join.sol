// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Join {
    uint256 public reserveX = 100;
    uint256 public reserveY = 150;
    uint256 public totalShares = 100;
    uint256 constant CAP = (1 << 60) - 1;

    function mint(uint256 dx, uint256 m) external {
        unchecked {
            uint256 x = reserveX;
            uint256 s = totalShares;
            require(dx <= CAP - x && m <= CAP - s && dx * s <= x * m);
            // Each product has at most four factors below 2^60.
            uint256 y = (x * reserveY * (s + m) * (s + m) - 1) / ((x + dx) * s * s) + 1;
            require(y <= CAP);
            reserveX = x + dx;
            reserveY = y;
            totalShares = s + m;
        }
    }
}
