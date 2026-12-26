// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Code for a proxy with the slot of ERC-1967. Its owner can replace it.
contract Meter {
    bytes32 private constant IMPLEMENTATION = 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc;
    address public owner;
    uint256 public total;

    function initialize() external {
        require(owner == address(0), "started");
        owner = msg.sender;
    }

    function add(uint256 amount) external returns (uint256) {
        require(msg.sender == owner, "owner");
        total += amount;
        return total;
    }

    function upgradeTo(address to) external {
        require(msg.sender == owner, "owner");
        bytes32 slot = IMPLEMENTATION;
        assembly {
            sstore(slot, to)
        }
    }
}
