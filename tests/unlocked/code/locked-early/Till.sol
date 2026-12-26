// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

interface IToken {
    function transfer(address to, uint256 amount) external returns (bool);
}

/// Pays first and writes afterwards. The lock is open again when the token is called.
contract Till {
    address public token;
    uint256 public total;
    uint256 private unlocked = 1;
    mapping(address => uint256) public owed;
    mapping(address => uint256) public limit;

    modifier lock() {
        require(unlocked == 1, "locked");
        unlocked = 0;
        _;
        unlocked = 1;
    }

    constructor(address token_, uint256 amount) {
        token = token_;
        owed[msg.sender] = amount;
        total = amount;
    }

    function set(uint256 most) external {
        limit[msg.sender] = most;
    }

    function move(address to, uint256 amount) external lock {
        require(owed[msg.sender] >= amount, "owed");
        unchecked { owed[msg.sender] -= amount; }
        owed[to] += amount;
    }

    function take(uint256 amount) external lock {
        uint256 had = owed[msg.sender];
        require(had >= amount, "owed");
        unlocked = 1;
        require(IToken(token).transfer(msg.sender, amount), "refused");
        unchecked {
            owed[msg.sender] = had - amount;
            total -= amount;
        }
    }
}
