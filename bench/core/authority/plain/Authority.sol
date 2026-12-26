// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Authority {
    address public owner;
    event Changed(address indexed previous, address indexed next, bool approved);
    error Denied(address caller);

    function claim() external {
        require(owner == address(0) && msg.sender != address(0));
        owner = msg.sender;
        emit Changed(address(0), msg.sender, true);
    }

    function rotate(address next, bool approved) external returns (address) {
        address previous = owner;
        require(previous != address(0));
        if (msg.sender != previous) revert Denied(msg.sender);
        require(approved && next != address(0));
        owner = next;
        emit Changed(previous, next, approved);
        return next;
    }
}
