// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract FractionalMeter {
    uint256 private accrued;

    function units() external view returns (uint256) {
        return accrued >> 64;
    }

    function credit(uint256 delta) external returns (uint256) {
        uint256 old = accrued;
        unchecked {
            require(delta <= type(uint128).max - old);
            uint256 next = old + delta;
            accrued = next;
            return next >> 64;
        }
    }
}
