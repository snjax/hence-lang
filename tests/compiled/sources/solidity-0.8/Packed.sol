// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// A position with four fields in one storage slot, and two fields of the contract in another one.
contract Packed {
    struct Position {
        uint128 amount;
        uint64 since;
        uint32 rate;
        bool open;
    }

    address public owner;
    uint96 public opened;
    mapping(address => Position) public positions;

    constructor() {
        owner = msg.sender;
    }

    function open(uint128 amount, uint32 rate) external {
        Position storage p = positions[msg.sender];
        require(!p.open, "open");
        require(amount > 0, "zero");
        positions[msg.sender] = Position(amount, uint64(block.timestamp), rate, true);
        opened += 1;
    }

    function add(uint128 amount) external {
        Position storage p = positions[msg.sender];
        require(p.open, "closed");
        p.amount += amount;
    }

    function setRate(address who, uint32 rate) external {
        require(msg.sender == owner, "owner");
        require(positions[who].open, "closed");
        positions[who].rate = rate;
    }

    function close() external returns (uint128 amount) {
        Position storage p = positions[msg.sender];
        require(p.open, "closed");
        amount = p.amount;
        delete positions[msg.sender];
        opened -= 1;
    }
}
