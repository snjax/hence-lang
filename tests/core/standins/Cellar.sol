// SPDX-License-Identifier: MIT
pragma solidity >=0.8.20;

interface ERC20 {
    function transfer(address, uint256) external returns (bool);
    function transferFrom(address, address, uint256) external returns (bool);
}

/// Stands in for the engine's output while the round runner is tested.
contract Cellar {
    ERC20 asset;
    address keeper;
    uint256 public total;
    uint256 public supply;
    mapping(address => uint256) public sharesOf;

    event Deposited(address indexed, uint256, uint256);
    event Redeemed(address indexed, uint256, uint256);
    event Spoiled(uint256);
    error OnlyKeeper(address);
    error NoShares();

    constructor(ERC20 token, address warden) {
        if (warden == address(0)) revert();
        (asset, keeper) = (token, warden);
    }

    function deposit(uint256 amount) external returns (uint256 bought) {
        bought = amount * (supply + 1) / (total + 1);
        if (bought == 0) revert NoShares();
        try asset.transferFrom(msg.sender, address(this), amount) returns (bool ok) { if (!ok) revert(); } catch { revert(); }
        sharesOf[msg.sender] += bought;
        supply += bought;
        total += amount;
        emit Deposited(msg.sender, amount, bought);
    }

    function redeem(uint256 units) external returns (uint256 paid) {
        paid = units * (total + 1) * 98 / ((supply + 1) * 100);
        if (sharesOf[msg.sender] < units) revert();
        sharesOf[msg.sender] -= units;
        supply -= units;
        total -= paid;
        try asset.transfer(msg.sender, paid) returns (bool ok) { if (!ok) revert(); } catch { revert(); }
        emit Redeemed(msg.sender, units, paid);
    }

    function spoil(uint256 amount) external {
        if (msg.sender != keeper) revert OnlyKeeper(msg.sender);
        if (total < amount) revert();
        total -= amount;
        try asset.transfer(keeper, amount) returns (bool ok) { if (!ok) revert(); } catch { revert(); }
        emit Spoiled(amount);
    }
}
