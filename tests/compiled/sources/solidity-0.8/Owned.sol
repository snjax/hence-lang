// SPDX-License-Identifier: MIT
pragma solidity ^0.8.4;

/// An owner who can hand over, a fee fixed at creation, and three phases.
contract Owned {
    enum Phase { Open, Paused, Closed }

    error NotOwner(address who);
    error WrongPhase(Phase phase);

    uint256 public immutable fee;
    address public owner;
    address public next;
    Phase public phase;

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    constructor(uint256 fee_) {
        require(fee_ <= 10_000, "fee");
        fee = fee_;
        owner = msg.sender;
    }

    function offer(address to) external onlyOwner {
        next = to;
    }

    function accept() external {
        require(msg.sender == next, "next");
        owner = next;
        next = address(0);
    }

    function pause() external onlyOwner {
        if (phase != Phase.Open) revert WrongPhase(phase);
        phase = Phase.Paused;
    }

    function resume() external onlyOwner {
        if (phase != Phase.Paused) revert WrongPhase(phase);
        phase = Phase.Open;
    }

    function close() external onlyOwner {
        phase = Phase.Closed;
    }

    function charge(uint256 amount) external view returns (uint256) {
        if (phase != Phase.Open) revert WrongPhase(phase);
        return amount * fee / 10_000;
    }
}
