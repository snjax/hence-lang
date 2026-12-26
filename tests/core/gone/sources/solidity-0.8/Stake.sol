// SPDX-License-Identifier: MIT
pragma solidity ^0.8.4;

interface IERC20 {
    function transfer(address to, uint256 value) external returns (bool);
    function transferFrom(address from, address to, uint256 value) external returns (bool);
}

/// Stakes of a token: the amount, the time and a mark of each stake in one storage slot, the owner and the count of stakes in
/// another, and the token in the code. solc up to 0.8.9 asks for the code of the token before each call and gives up without
/// a reason if there is none, so the proof needs the excuse of an address without code beside the packed fields.
contract Stake {
    struct Position {
        uint128 amount;
        uint64 since;
        bool open;
    }

    IERC20 public immutable token;
    address public owner;
    uint96 public count;
    mapping(address => Position) public positions;

    constructor(IERC20 token_) {
        token = token_;
        owner = msg.sender;
    }

    function stake(uint128 amount) external {
        require(!positions[msg.sender].open, "open");
        require(amount > 0, "zero");
        positions[msg.sender] = Position(amount, uint64(block.timestamp), true);
        count += 1;
        require(token.transferFrom(msg.sender, address(this), amount), "in");
    }

    function unstake() external returns (uint128 amount) {
        require(positions[msg.sender].open, "closed");
        amount = positions[msg.sender].amount;
        delete positions[msg.sender];
        count -= 1;
        require(token.transfer(msg.sender, amount), "out");
    }
}
