// SPDX-License-Identifier: MIT
pragma solidity >=0.8.28;

contract Schedule {
    address private owner;
    uint256 private initial;
    uint256 private target;
    uint256 private started;
    uint256 private deadline;

    event Scheduled(uint256 initial, uint256 target, uint256 started, uint256 deadline);
    event Frozen(uint256 rate, uint256 time);

    constructor(uint256 rate) {
        owner = msg.sender;
        initial = target = rate;
    }

    function price() private view returns (uint256) {
        if (block.timestamp >= deadline) return target;
        uint256 a = initial;
        uint256 b = target;
        bool rising = a < b;
        unchecked {
            uint256 distance = rising ? b - a : a - b;
            uint256 elapsed = block.timestamp - started;
            uint256 product = distance * elapsed;
            require(elapsed == 0 || product / elapsed == distance);
            uint256 step = product / (deadline - started);
            return rising ? a + step : a - step;
        }
    }

    function current() external view returns (uint256) { return price(); }

    function schedule(uint256 rate, uint256 untilTime) external {
        require(msg.sender == owner);
        unchecked {
            uint256 soonest = block.timestamp + 3600;
            require(soonest >= block.timestamp && untilTime >= soonest);
        }
        require(rate > 0 && rate < 10000);
        uint256 x = price();
        initial = x;
        target = rate;
        started = block.timestamp;
        deadline = untilTime;
        emit Scheduled(x, rate, block.timestamp, untilTime);
    }

    function freeze() external {
        require(msg.sender == owner);
        uint256 x = price();
        initial = target = x;
        started = deadline = block.timestamp;
        emit Frozen(x, block.timestamp);
    }
}
