// SPDX-License-Identifier: MIT
pragma solidity ^0.8.4;

/// Choices whose two ways go on in the same code: a fee by the amount, a first member who starts the clock, and a clock that
/// may stand still.
contract Tiers {
    mapping(address => uint256) public shares;
    uint256 public total;
    uint256 public fees;
    uint256 public members;
    uint256 public last;
    uint256 public age;

    event Joined(address indexed who, uint256 made, uint256 fee);

    function join(uint256 amount) external returns (uint256) {
        uint256 fee = amount > 1000 ? amount / 100 : 10;
        if (total == 0) {
            fee = fee + 5;
            last = block.timestamp;
        }
        require(amount > fee, "fee");
        uint256 made = amount - fee;
        if (block.timestamp != last) {
            age = age + (block.timestamp - last);
            last = block.timestamp;
        }
        if (shares[msg.sender] == 0) {
            members = members + 1;
        }
        fees = fees + fee;
        total = total + made;
        shares[msg.sender] = shares[msg.sender] + made;
        emit Joined(msg.sender, made, fee);
        return made;
    }
}
