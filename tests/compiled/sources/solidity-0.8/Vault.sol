// SPDX-License-Identifier: MIT
pragma solidity ^0.8.4;

interface IERC20 {
    function transfer(address to, uint256 value) external returns (bool);
    function transferFrom(address from, address to, uint256 value) external returns (bool);
    function balanceOf(address who) external view returns (uint256);
}

/// Shares in the tokens that the contract holds.
contract Vault {
    IERC20 public immutable asset;
    uint256 public totalShares;
    mapping(address => uint256) public sharesOf;

    event Deposit(address indexed who, uint256 amount, uint256 shares);
    event Redeem(address indexed who, uint256 amount, uint256 shares);

    constructor(IERC20 asset_) {
        asset = asset_;
    }

    function deposit(uint256 amount) external returns (uint256 shares) {
        uint256 held = asset.balanceOf(address(this));
        shares = totalShares == 0 ? amount : amount * totalShares / held;
        require(shares > 0, "zero");
        totalShares += shares;
        sharesOf[msg.sender] += shares;
        require(asset.transferFrom(msg.sender, address(this), amount), "in");
        emit Deposit(msg.sender, amount, shares);
    }

    function redeem(uint256 shares) external returns (uint256 amount) {
        require(sharesOf[msg.sender] >= shares, "shares");
        require(shares > 0, "zero");
        amount = shares * asset.balanceOf(address(this)) / totalShares;
        sharesOf[msg.sender] -= shares;
        totalShares -= shares;
        require(asset.transfer(msg.sender, amount), "out");
        emit Redeem(msg.sender, amount, shares);
    }
}
