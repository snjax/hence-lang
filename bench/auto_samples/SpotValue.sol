// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract SpotValue {
    function value(uint256 price, uint256 quantity) external view returns (uint256) {
        require(price < 2**128 && quantity < 2**128);
        unchecked { return (price * quantity) >> 96; }
    }
}
