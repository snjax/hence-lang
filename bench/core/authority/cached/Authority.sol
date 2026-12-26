// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

// As ../plain, but the caller is the previous owner in every call that succeeds, so it need not be kept apart.
contract Authority {
    address public owner;
    event Changed(address indexed previous, address indexed next, bool approved);
    error Denied(address caller);

    function claim() external {
        require(owner == address(0));
        require(msg.sender != address(0));
        owner = msg.sender;
        emit Changed(address(0), msg.sender, true);
    }

    function rotate(address next, bool approved) external returns (address) {
        address previous = owner;
        if (msg.sender != previous) {
            require(previous != address(0));
            revert Denied(msg.sender);
        }
        require(previous != address(0));
        require(approved);
        require(next != address(0));
        owner = next;
        emit Changed(msg.sender, next, true);
        return next;
    }
}
