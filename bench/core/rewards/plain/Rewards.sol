// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Rewards {
    mapping(address => uint256) public balanceOf;
    event Transfer(address indexed from, address indexed to, uint256 amount);
    error InsufficientBalance(uint256 amount);
    error BalanceOverflow(uint256 amount);

    function earn(uint256 amount) external {
        credit(msg.sender, amount);
    }

    function credit(address to, uint256 amount) private {
        unchecked {
            if (amount > type(uint256).max - balanceOf[to]) revert BalanceOverflow(amount);
            balanceOf[to] += amount;
        }
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        unchecked {
            if (amount > balanceOf[msg.sender]) revert InsufficientBalance(amount);
            balanceOf[msg.sender] -= amount;
            credit(to, amount);
            emit Transfer(msg.sender, to, amount);
            return true;
        }
    }
}
