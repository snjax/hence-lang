// SPDX-License-Identifier: MIT
pragma solidity >=0.5.0 <0.8.0;

/// A table of four rows and four columns: a mapping in a mapping, records of two slots, and an array of fixed length.
contract Grid {
    struct Cell {
        uint256 value;
        address by;
        uint48 since;
        uint48 count;
    }

    mapping(uint256 => mapping(uint256 => Cell)) private cells;
    uint256[4] public sums;

    function put(uint256 x, uint256 y, uint256 value) external {
        require(x < 4 && y < 4, "outside");
        Cell storage c = cells[x][y];
        sums[x] = plus(minus(sums[x], c.value), value);
        c.value = value;
        c.by = msg.sender;
        c.since = uint48(block.timestamp);
        c.count += 1;
    }

    function read(uint256 x, uint256 y) external view returns (uint256 value, address by, uint48 since, uint48 count) {
        Cell memory c = cells[x][y];
        return (c.value, c.by, c.since, c.count);
    }

    function row(uint256 x) external view returns (uint256[4] memory values) {
        for (uint256 y = 0; y < 4; y++) values[y] = cells[x][y].value;
    }

    function total() external view returns (uint256 s) {
        for (uint256 x = 0; x < 4; x++) s = plus(s, sums[x]);
    }

    function plus(uint256 a, uint256 b) internal pure returns (uint256 c) {
        c = a + b;
        require(c >= a, "overflow");
    }

    function minus(uint256 a, uint256 b) internal pure returns (uint256) {
        require(b <= a, "underflow");
        return a - b;
    }
}
