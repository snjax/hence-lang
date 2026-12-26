// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

interface IToken {
    function transfer(address to, uint256 amount) external returns (bool);
}

interface IHook {
    function ping(uint256 amount) external;
}

/// Looks for the code of the bell before the transfer, and gives up after it if there was none then.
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
        address there = bell;
        uint256 size;
        assembly { size := extcodesize(there) }
        require(IToken(token).transfer(msg.sender, amount), "refused");
        // The bell may have got code during the transfer, but this looked before it.
        if (size == 0) { assembly { revert(0, 0) } }
        IHook(there).ping(amount);
    }
}
