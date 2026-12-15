// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Count {
    uint256 private total;

    function count() external view returns (uint256) {
        return total;
    }

    function increase(uint256 n) external {
        unchecked {
            uint256 prior = total;
            uint256 next = prior + n;
            require(next >= prior);
            total = next;
        }
    }
}
