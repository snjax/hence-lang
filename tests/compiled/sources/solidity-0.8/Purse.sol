// SPDX-License-Identifier: MIT
pragma solidity ^0.8.4;

/// Everybody pays ether in and takes his own out again.
contract Purse {
    mapping(address => uint256) public paid;

    event Paid(address indexed who, uint256 amount);
    event Taken(address indexed who, uint256 amount);

    receive() external payable {
        put(msg.sender, msg.value);
    }

    function pay() external payable {
        put(msg.sender, msg.value);
    }

    function take(uint256 amount) external {
        require(paid[msg.sender] >= amount, "too much");
        paid[msg.sender] -= amount;
        (bool done, ) = msg.sender.call{value: amount}("");
        require(done, "refused");
        emit Taken(msg.sender, amount);
    }

    function put(address who, uint256 amount) private {
        paid[who] += amount;
        emit Paid(who, amount);
    }
}
