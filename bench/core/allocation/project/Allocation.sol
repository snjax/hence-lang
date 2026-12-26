// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Allocation {
    uint256 private free = 10000;

    function allocate(uint256 amount, uint256 fee) external {
        uint256 left = free;
        require(amount <= left);
        unchecked {
            left -= amount;
            require(fee <= left);
            free = left - fee;
        }
    }

    function available() external view returns (uint256) { return free; }
}
