// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Buckets {
    address private owner;
    uint256 private left;
    uint256 private right;
    uint256 private reserve;

    event Updated(address indexed next, uint256 amount);

    constructor() {
        owner = msg.sender;
        left = 1000000;
    }

    function manager() external view returns (address) { return owner; }

    function rotateLeft() external {
        require(msg.sender == owner);
        (left, right, reserve) = (right, reserve, left);
    }

    function appoint(address next) external {
        require(msg.sender == owner);
        owner = next;
        emit Updated(next, right);
    }

    function available() external view returns (uint256) { return left; }

    function rotateRight() external {
        require(msg.sender == owner);
        uint256 prior = right;
        (left, right, reserve) = (reserve, left, prior);
        emit Updated(msg.sender, prior);
    }

    function move(uint256 amount) external {
        require(msg.sender == owner);
        unchecked {
            uint256 balance = left;
            require(amount <= balance);
            uint256 prior = right;
            uint256 credit = prior + amount;
            require(credit >= prior);
            left = balance - amount;
            right = credit;
            emit Updated(msg.sender, credit);
        }
    }

    function pending() external view returns (uint256) { return right; }
}
