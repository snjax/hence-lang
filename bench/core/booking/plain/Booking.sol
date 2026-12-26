// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Booking {
    uint256 private held;
    error ZeroAmount();
    error NoRoom(address caller, uint256 amount, uint256 free);
    error Shortfall(uint256 missing);

    function available() external view returns (uint256) {
        unchecked { return 10000 - held; }
    }

    function book(uint256 amount) external returns (uint256) {
        if (amount == 0) revert ZeroAmount();
        unchecked {
            uint256 free = 10000 - held;
            if (amount > free) revert NoRoom(msg.sender, amount, free);
            return held += amount;
        }
    }

    function cancel(uint256 amount) external {
        if (amount == 0) revert ZeroAmount();
        unchecked {
            if (amount > held) revert Shortfall(amount - held);
            held -= amount;
        }
    }
}
