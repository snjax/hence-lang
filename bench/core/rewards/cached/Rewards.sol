// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

// As ../plain, but each balance is read once and its place is computed once.
contract Rewards {
    mapping(address => uint256) public balanceOf;
    event Transfer(address indexed from, address indexed to, uint256 amount);
    error InsufficientBalance(uint256 amount);
    error BalanceOverflow(uint256 amount);

    function earn(uint256 amount) external {
        unchecked {
            uint256 sum = balanceOf[msg.sender] + amount;
            if (sum < amount) revert BalanceOverflow(amount);
            balanceOf[msg.sender] = sum;
        }
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        unchecked {
            uint256 have = balanceOf[msg.sender];
            if (amount > have) revert InsufficientBalance(amount);
            balanceOf[msg.sender] = have - amount;
            uint256 sum = balanceOf[to] + amount;
            if (sum < amount) revert BalanceOverflow(amount);
            balanceOf[to] = sum;
            emit Transfer(msg.sender, to, amount);
            return true;
        }
    }
}
