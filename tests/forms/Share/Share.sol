// SPDX-License-Identifier: MIT
pragma solidity ^0.6.12;

// solc before 0.8 ends a division by zero with INVALID, which takes all gas. In `part` a caller gets there, in the
// others the code has excluded it before, each time in another way.
contract Share {
    uint256 public pot = 1000;

    function part(uint256 n) external view returns (uint256) {
        return pot/n;
    }

    function some(uint256 n) external view returns (uint256) {
        require(n > 0, "nobody is here");
        return pot/n;
    }

    function between(uint256 a, uint256 b) external view returns (uint256) {
        if (a >= b) return 0;
        return pot/(b-a);
    }

    function either(uint256 a, uint256 b) external view returns (uint256) {
        if (a == 0 && b == 0) return pot;
        require(a+b >= a, "too much");
        return pot/(a+b);
    }
}
