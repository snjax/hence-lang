// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

interface IToken {
    function transfer(address to, uint256 amount) external returns (bool);
}

/// Gives up before the call if the caller has no code, and not the token.
contract Till {
    address public token;
    mapping(address => uint256) public owed;

    constructor(address token_, uint256 amount) {
        token = token_;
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
        address there = msg.sender;
        assembly { if iszero(extcodesize(there)) { revert(0, 0) } }
        require(IToken(token).transfer(msg.sender, amount), "refused");
    }
}
