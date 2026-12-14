// SPDX-License-Identifier: MIT
pragma solidity >=0.8.24;

// The proxy uses the same first two slots. Grant and debit for address a occupy 2+2a and 3+2a.
contract QuotaReporting {
    uint256 private route;
    uint256 private admin;

    constructor() {
        route = 1;
        admin = uint160(msg.sender);
    }

    function consume(uint256 amount) external {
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

    function rebase() external {
        require(admin == uint160(msg.sender));
        admin = uint256(uint160(msg.sender)) | (1 << 160);
    }

    function spentMilli(address who) external view returns (uint256 result) {
        require(admin >> 160 != 0);
        assembly { result := mul(1000, sload(add(3, shl(1, who)))) }
    }
}
