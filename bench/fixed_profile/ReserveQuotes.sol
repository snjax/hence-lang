// SPDX-License-Identifier: MIT
pragma solidity >=0.8.30;

contract ReserveQuotes {
    address private coinX;
    address private coinY;
    uint256 transient private locked;

    constructor(address first, address second) {
        coinX = first;
        coinY = second;
    }

    function balance(address token) private view returns (uint256 result) {
        assembly ("memory-safe") {
            mstore(0, 0x70a08231) // balanceOf(address)
            mstore(32, address())
            let ok := staticcall(gas(), token, 28, 36, 0, 32)
            result := mload(0)
            if iszero(and(ok, eq(returndatasize(), 32))) { revert(0, 0) }
            if iszero(result) { revert(0, 0) }
        }
    }

    function quoteIn(address input, address output, uint256 n) private view returns (uint256 price) {
        require(locked == 0);
        require(n != 0);
        uint256 x = balance(input);
        uint256 y = balance(output);
        // Both reserves are positive. Reject intermediate overflows with empty data.
        assembly ("memory-safe") {
            if gt(n, div(not(0), 997)) { revert(0, 0) }
            let net := mul(n, 997)
            if gt(net, div(not(0), y)) { revert(0, 0) }
            if gt(x, div(sub(not(0), net), 1000)) { revert(0, 0) }
            price := div(mul(net, y), add(mul(x, 1000), net))
        }
    }

    function sellX(uint256 n) external view returns (uint256) {
        return quoteIn(coinX, coinY, n);
    }

    function sellY(uint256 n) external view returns (uint256) {
        return quoteIn(coinY, coinX, n);
    }
}
