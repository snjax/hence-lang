// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract ProductBand {
    uint256 private x = 1_000_000;
    uint256 public reserve = 5_000_000;
    uint256 private k = 5_000_000_000_000;

    function sell(uint256 amount) external {
        unchecked {
            require(amount <= type(uint112).max - x);
            k = x * reserve;
            x += amount;
            reserve = (k - 1) / x + 1;
        }
    }
}
