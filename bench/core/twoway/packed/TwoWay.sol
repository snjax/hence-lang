// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract TwoWay {
    uint256 private pair = 1_000_000 | (5_000_000 << 112);

    function reserves(uint256 i) external view returns (uint256) {
        require(i < 2);
        return uint112(pair >> (112 * i));
    }

    function sell(uint256 i, uint256 j, uint256 amount) external {
        unchecked {
            require(i < 2 && j < 2 && i != j);
            uint256 z = pair;
            uint256 x = uint112(z >> (112 * i));
            uint256 y = uint112(z >> (112 * j));
            require(amount <= type(uint112).max - x);
            pair = ((x + amount) << (112 * i)) | (((x * y - 1) / (x + amount) + 1) << (112 * j));
        }
    }
}
