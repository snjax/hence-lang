// SPDX-License-Identifier: MIT
pragma solidity >=0.5.0 <0.8.0;

interface IERC20 {
    function transfer(address to, uint256 value) external returns (bool);
    function balanceOf(address who) external view returns (uint256);
}

/// Sells its tokens for ether. The price comes from what it holds of both.
contract Pool {
    IERC20 public token;

    event Bought(address indexed who, uint256 paid, uint256 tokens);

    constructor(IERC20 token_) public {
        token = token_;
    }

    function price(uint256 amount) external view returns (uint256) {
        uint256 held = token.balanceOf(address(this));
        uint256 ether_ = address(this).balance + amount;
        require(ether_ >= amount, "overflow");
        return times(amount, held) / ether_;
    }

    function buy(uint256 least) external payable returns (uint256 tokens) {
        uint256 held = token.balanceOf(address(this));
        require(msg.value > 0, "zero");
        tokens = times(msg.value, held) / address(this).balance;
        require(tokens >= least, "least");
        require(token.transfer(msg.sender, tokens), "out");
        emit Bought(msg.sender, msg.value, tokens);
    }

    function times(uint256 a, uint256 b) internal pure returns (uint256 c) {
        c = a * b;
        require(a == 0 || c / a == b, "overflow");
    }
}
