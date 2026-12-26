// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

// As ../plain, but each call reads its storage once.
contract Booking {
    uint256 private held;
    error ZeroAmount();
    error NoRoom(address caller, uint256 amount, uint256 free);
    error Shortfall(uint256 missing);

    function available() external view returns (uint256) {
        unchecked { return 10000 - held; }
    }

    function book(uint256 amount) external returns (uint256 now_) {
        if (amount == 0) revert ZeroAmount();
        unchecked {
            uint256 before = held;
            if (amount > 10000 - before) revert NoRoom(msg.sender, amount, 10000 - before);
            now_ = before + amount;
            held = now_;
        }
    }

    function cancel(uint256 amount) external {
        if (amount == 0) revert ZeroAmount();
        unchecked {
            uint256 before = held;
            if (amount > before) revert Shortfall(amount - before);
            held = before - amount;
        }
    }
}
