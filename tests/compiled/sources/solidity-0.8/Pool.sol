// SPDX-License-Identifier: MIT
pragma solidity ^0.8.4;

interface IERC20 {
    function transfer(address to, uint256 value) external returns (bool);
    function balanceOf(address who) external view returns (uint256);
}

/// Sells its tokens for ether. The price comes from what it holds of both.
contract Pool {
    IERC20 public immutable token;

    event Bought(address indexed who, uint256 paid, uint256 tokens);

    constructor(IERC20 token_) {
        token = token_;
    }

    function price(uint256 amount) external view returns (uint256) {
        uint256 held = token.balanceOf(address(this));
        return amount * held / (address(this).balance + amount);
    }

    function buy(uint256 least) external payable returns (uint256 tokens) {
        uint256 held = token.balanceOf(address(this));
        require(msg.value > 0, "zero");
        tokens = msg.value * held / address(this).balance;
        require(tokens >= least, "least");
        require(token.transfer(msg.sender, tokens), "out");
        emit Bought(msg.sender, msg.value, tokens);
    }
}
