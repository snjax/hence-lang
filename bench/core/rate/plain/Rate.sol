// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Rate {
    uint256 private budget;
    uint256 private units = 1;
    uint256 public price;

    function add(uint256 amount, uint256 count) external {
        unchecked {
            require(amount <= type(uint112).max - budget && count <= type(uint112).max - units);
            budget += amount;
            units += count;
            price = budget / units;
        }
    }
}
