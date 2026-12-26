// SPDX-License-Identifier: MIT
pragma solidity >=0.5.0 <0.8.0;

/// A list in storage, and loops over it and over a list in the calldata.
contract Lists {
    uint256[] public items;

    function push(uint256 x) external {
        items.push(x);
    }

    function drop() external returns (uint256 x) {
        require(items.length > 0, "empty");
        x = items[items.length - 1];
        items.pop();
    }

    function set(uint256 i, uint256 x) external {
        items[i] = x;
    }

    function extend(uint256[] calldata xs) external {
        for (uint256 i = 0; i < xs.length; i++) items.push(xs[i]);
    }

    function size() external view returns (uint256) {
        return items.length;
    }

    function sum() external view returns (uint256 s) {
        for (uint256 i = 0; i < items.length; i++) s = plus(s, items[i]);
    }

    function sumOf(uint256[] calldata xs) external pure returns (uint256 s) {
        for (uint256 i = 0; i < xs.length; i++) s = plus(s, xs[i]);
    }

    function plus(uint256 a, uint256 b) internal pure returns (uint256 c) {
        c = a + b;
        require(c >= a, "overflow");
    }
}
