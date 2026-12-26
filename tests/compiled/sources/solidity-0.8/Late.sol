// SPDX-License-Identifier: MIT
pragma solidity ^0.8.4;

/// Balances with an allowance that is looked at after the transfer, as in older versions of OpenZeppelin.
contract Late {
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    uint256 public totalSupply;

    constructor() {
        totalSupply = 10**24;
        balanceOf[msg.sender] = 10**24;
    }

    function approve(address spender, uint256 value) external {
        allowance[msg.sender][spender] = value;
    }

    function transferFrom(address from, address to, uint256 value) external {
        require(balanceOf[from] >= value, "balance");
        balanceOf[from] = balanceOf[from] - value;
        balanceOf[to] = balanceOf[to] + value;
        require(allowance[from][msg.sender] >= value, "allowance");
        allowance[from][msg.sender] = allowance[from][msg.sender] - value;
    }
}
