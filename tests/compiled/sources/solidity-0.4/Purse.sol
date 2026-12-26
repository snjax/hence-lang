// SPDX-License-Identifier: MIT
pragma solidity ^0.4.24;

/// Everybody pays ether in and takes his own out again.
contract Purse {
    mapping(address => uint256) public paid;

    event Paid(address indexed who, uint256 amount);
    event Taken(address indexed who, uint256 amount);

    function() external payable {
        put(msg.sender, msg.value);
    }

    function pay() external payable {
        put(msg.sender, msg.value);
    }

    function take(uint256 amount) external {
        require(paid[msg.sender] >= amount, "too much");
        paid[msg.sender] -= amount;
        msg.sender.transfer(amount);
        emit Taken(msg.sender, amount);
    }

    function put(address who, uint256 amount) private {
        paid[who] = plus(paid[who], amount);
        emit Paid(who, amount);
    }

    function plus(uint256 a, uint256 b) internal pure returns (uint256 c) {
        c = a + b;
        require(c >= a, "overflow");
    }
}
