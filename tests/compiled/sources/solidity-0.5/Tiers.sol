// SPDX-License-Identifier: MIT
pragma solidity >=0.5.0 <0.8.0;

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
            age = plus(age, minus(block.timestamp, last));
            last = block.timestamp;
        }
        if (shares[msg.sender] == 0) {
            members = plus(members, 1);
        }
        fees = plus(fees, fee);
        total = plus(total, made);
        shares[msg.sender] = plus(shares[msg.sender], made);
        emit Joined(msg.sender, made, fee);
        return made;
    }

    function plus(uint256 a, uint256 b) internal pure returns (uint256 c) {
        c = a + b;
        require(c >= a, "overflow");
    }

    function minus(uint256 a, uint256 b) internal pure returns (uint256) {
        require(a >= b, "underflow");
        return a - b;
    }
}
