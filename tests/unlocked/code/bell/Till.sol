// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

interface IToken {
    function transfer(address to, uint256 amount) external returns (bool);
}

interface IHook {
    function ping(uint256 amount) external;
}

/// Pays out a token and then rings a bell, as solc writes it.
contract Till {
    address public token;
    address public bell;
    mapping(address => uint256) public owed;

    constructor(address token_, address bell_, uint256 amount) {
        token = token_;
        bell = bell_;
        owed[msg.sender] = amount;
    }

    function move(address to, uint256 amount) external {
        require(owed[msg.sender] >= amount, "owed");
        unchecked { owed[msg.sender] -= amount; }
        owed[to] += amount;
    }

    function take(uint256 amount) external {
        require(owed[msg.sender] >= amount, "owed");
        unchecked { owed[msg.sender] -= amount; }
        require(IToken(token).transfer(msg.sender, amount), "refused");
        IHook(bell).ping(amount);
    }
}
