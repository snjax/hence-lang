// SPDX-License-Identifier: MIT
pragma solidity ^0.8.4;
/// Only the constructor uses this role. The optimiser computes the hash of its name and of the slot.
contract Guard {
    mapping(bytes32 => mapping(address => bool)) public has;
    constructor() { has[keccak256("PAUSER")][msg.sender] = true; }
    function give(bytes32 role, address who) external {
        require(has[role][msg.sender], "role");
        has[role][who] = true;
    }
}
