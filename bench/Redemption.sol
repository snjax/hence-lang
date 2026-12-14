// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Redemption {
    uint256 private remaining = 10000;
    error Invalid(uint256);
    error Closed();

    function available() external view returns (uint256) {
        return remaining;
    }

    function redeem(uint256 amount) external returns (uint256 left) {
        require(amount > 0);
        uint256 balance = remaining;
        require(amount <= balance);
        unchecked { left = balance - amount; }
        remaining = left;
    }

    function claim(uint256 amount, uint256 limit) external {
        if (amount > limit) revert Invalid(amount);
        uint256 balance = remaining;
        if (amount > balance) revert Invalid(amount);
        unchecked { remaining = balance - amount; }
    }

    function reserve(uint256 amount, uint256 flag) external {
        uint256 balance = remaining;
        if (amount > balance) revert Invalid(amount);
        if (flag == 0) revert Closed();
        unchecked { remaining = balance - amount; }
    }

    function withdraw(uint256 amount) external {
        if (amount == 0) revert Closed();
        uint256 balance = remaining;
        if (amount > balance) revert Invalid(amount);
        unchecked { remaining = balance - amount; }
    }
}
