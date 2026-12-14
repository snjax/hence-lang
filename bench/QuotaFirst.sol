// SPDX-License-Identifier: MIT
pragma solidity >=0.8.24;

// The proxy uses the same first two slots. Grant and debit for address a occupy 2+2a and 3+2a.
contract QuotaFirst {
    uint256 private route;
    uint256 private admin;

    constructor() {
        route = 1;
        admin = uint160(msg.sender);
    }

    function setLimit(address who, uint256 amount) external {
        require(admin == uint160(msg.sender) && route == 1 && amount <= 1e24);
        assembly { sstore(add(2, shl(1, who)), amount) }
    }

    function upgrade() external {
        require(admin == uint160(msg.sender) && route == 1);
        route = 2;
    }

    function consume(uint256 amount) external {
        require(route == 2);
        assembly {
            let key := add(2, shl(1, caller()))
            let spent := sload(add(key, 1))
            if gt(amount, sub(sload(key), spent)) { revert(0, 0) }
            sstore(add(key, 1), add(spent, amount))
        }
    }

    function available(address who) external view returns (uint256 result) {
        assembly {
            let key := add(2, shl(1, who))
            result := sub(sload(key), sload(add(key, 1)))
        }
    }
}
