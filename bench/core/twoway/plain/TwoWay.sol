// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract TwoWay {
    uint256[2] private coins = [uint256(1_000_000), 5_000_000];

    function reserves(uint256 i) external view returns (uint256) {
        require(i < 2);
        return coins[i];
    }

    function sell(uint256 i, uint256 j, uint256 amount) external {
        unchecked {
            require(i < 2 && j < 2 && i != j && amount <= type(uint112).max - coins[i]);
            uint256 k = coins[i] * coins[j];
            coins[i] += amount;
            coins[j] = (k - 1) / coins[i] + 1;
        }
    }
}
