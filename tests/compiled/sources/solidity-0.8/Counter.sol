// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// Everybody has a counter of his own, and there is one for all together.
contract Counter {
    mapping(address => uint256) public count;
    uint256 public total;

    event Bumped(address indexed who, uint256 by);

    function bump(uint256 by) external returns (uint256) {
        require(by > 0, "zero");
        total += by;
        count[msg.sender] += by;
        emit Bumped(msg.sender, by);
        return count[msg.sender];
    }

    function clear() external {
        total -= count[msg.sender];
        count[msg.sender] = 0;
    }
}
