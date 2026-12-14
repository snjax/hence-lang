// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

// Two fixed token implementations, installed by CREATE before this proxy.
contract TokenProxy {
    event Transfer(address indexed from, address indexed to, uint256 value);
    error ERC20InvalidReceiver(address receiver);
    mapping(address => uint256) private balances;

    constructor() {
        if (msg.sender == address(0)) revert ERC20InvalidReceiver(msg.sender);
        balances[msg.sender] = 1e24;
        emit Transfer(address(0), msg.sender, 1e24);
    }

    function upgrade() external {
        require(uint160(msg.sender) == 0x00f39fd6e51aad88f6f4ce6ab8827279cfffb92266);
        assembly { sstore(not(0), 1) }
    }

    fallback() external payable {
        assembly {
            let target := 0x5fbdb2315678afecb367f032d93f642f64180aa3
            if sload(not(0)) { target := 0xe7f1725e7734ce288f8367e1bb143e90bb3f0512 }
            calldatacopy(0, 0, calldatasize())
            // The longest ERC-20 error has a selector and three arguments.
            if iszero(delegatecall(gas(), target, 0, calldatasize(), 0, 100)) {
                revert(0, returndatasize())
            }
            return(0, returndatasize())
        }
    }
}
