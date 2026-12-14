// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Reserve {
    uint256 private held;

    function available() external view returns (uint256) {
        unchecked { return 10000 - held; }
    }

    function book(uint256 amount) external returns (uint256 n) {
        uint256 x = held;
        unchecked {
            require(amount <= 10000 - x);
            n = x + amount;
            held = n;
        }
    }

    function cancel(uint256 amount) external {
        uint256 x = held;
        // Preserve static write priority even on excess debits.
        unchecked { held = x - amount; }
        require(amount <= x);
    }
}
