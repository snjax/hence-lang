// SPDX-License-Identifier: MIT
pragma solidity >=0.5.0 <0.8.0;

/// An owner who can hand over, a fee fixed at creation, and three phases.
contract Owned {
    enum Phase { Open, Paused, Closed }

    uint256 public fee;
    address public owner;
    address public next;
    Phase public phase;

    modifier onlyOwner() {
        require(msg.sender == owner, "owner");
        _;
    }

    constructor(uint256 fee_) public {
        require(fee_ <= 10000, "fee");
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
        require(phase == Phase.Open, "phase");
        phase = Phase.Paused;
    }

    function resume() external onlyOwner {
        require(phase == Phase.Paused, "phase");
        phase = Phase.Open;
    }

    function close() external onlyOwner {
        phase = Phase.Closed;
    }

    function charge(uint256 amount) external view returns (uint256) {
        require(phase == Phase.Open, "phase");
        return times(amount, fee) / 10000;
    }

    function times(uint256 a, uint256 b) internal pure returns (uint256 c) {
        c = a * b;
        require(a == 0 || c / a == b, "overflow");
    }
}
