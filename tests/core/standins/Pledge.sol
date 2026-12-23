// SPDX-License-Identifier: MIT
pragma solidity >=0.8.20;

interface ERC20 {
    function transfer(address, uint256) external returns (bool);
    function transferFrom(address, address, uint256) external returns (bool);
}

interface Feed {
    function price(address) external view returns (uint256);
}

/// Stands in for the engine's output while the round runner is tested.
contract Pledge {
    ERC20 gold;
    ERC20 coin;
    Feed feed;
    uint256 closing;
    uint256 public available;
    mapping(address => uint256) public pledgedOf;
    mapping(address => uint256) public debtOf;

    event Funded(address indexed, uint256);
    event Pledged(address indexed, uint256);
    event Released(address indexed, uint256);
    event Borrowed(address indexed, uint256, uint256);
    event Repaid(address indexed, uint256);
    event Seized(address indexed, address indexed, uint256, uint256);
    error Closed(uint256);
    error NotCovered();
    error StillCovered();

    constructor(ERC20 metal, ERC20 money, Feed source) {
        (gold, coin, feed, closing) = (metal, money, source, block.timestamp + 30 days);
    }

    function pull(ERC20 token, uint256 amount) private {
        try token.transferFrom(msg.sender, address(this), amount) returns (bool ok) { if (!ok) revert(); } catch { revert(); }
    }

    function pay(ERC20 token, uint256 amount) private {
        try token.transfer(msg.sender, amount) returns (bool ok) { if (!ok) revert(); } catch { revert(); }
    }

    function covered(uint256 pledged, uint256 debt) private view returns (bool) {
        try feed.price(address(gold)) returns (uint256 price) { return debt * 150 <= pledged * price * 100; } catch { revert(); }
    }

    function fund(uint256 amount) external {
        pull(coin, amount);
        available += amount;
        emit Funded(msg.sender, amount);
    }

    function pledge(uint256 amount) external {
        pull(gold, amount);
        pledgedOf[msg.sender] += amount;
        emit Pledged(msg.sender, amount);
    }

    function release(uint256 amount) external {
        if (amount > pledgedOf[msg.sender]) revert();
        pledgedOf[msg.sender] -= amount;
        if (!covered(pledgedOf[msg.sender], debtOf[msg.sender])) revert NotCovered();
        pay(gold, amount);
        emit Released(msg.sender, amount);
    }

    function borrow(uint256 amount) external returns (uint256 owed) {
        if (block.timestamp >= closing) revert Closed(closing);
        owed = (amount * 101 + 99) / 100;
        debtOf[msg.sender] += owed;
        if (!covered(pledgedOf[msg.sender], debtOf[msg.sender])) revert NotCovered();
        if (available < amount) revert();
        available -= amount;
        pay(coin, amount);
        emit Borrowed(msg.sender, amount, owed);
    }

    function repay(uint256 amount) external {
        if (debtOf[msg.sender] < amount) revert();
        pull(coin, amount);
        debtOf[msg.sender] -= amount;
        available += amount;
        emit Repaid(msg.sender, amount);
    }

    function seize(address user) external {
        (uint256 debt, uint256 pledged) = (debtOf[user], pledgedOf[user]);
        if (covered(pledged, debt)) revert StillCovered();
        (debtOf[user], pledgedOf[user]) = (0, 0);
        available += debt;
        pull(coin, debt);
        pay(gold, pledged);
        emit Seized(user, msg.sender, debt, pledged);
    }
}
