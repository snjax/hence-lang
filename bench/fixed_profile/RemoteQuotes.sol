// SPDX-License-Identifier: MIT
pragma solidity >=0.8.30;

contract RemoteQuotes {
    address private token;
    uint256 private reserve;
    uint256 transient private locked;

    constructor(address asset, uint256 initialReserve) {
        token = asset;
        reserve = initialReserve;
    }

    function balance(uint256 n) private view returns (uint256 y) {
        require(locked == 0);
        require(n != 0);
        address asset = token;
        assembly ("memory-safe") {
            mstore(0, 0x70a08231) // balanceOf(address)
            mstore(32, address())
            let ok := staticcall(gas(), asset, 28, 36, 0, 32)
            if iszero(and(ok, eq(returndatasize(), 32))) { revert(0, 0) }
            y := mload(0)
        }
    }

    // Every checked operation uses an empty revert, including overflow.
    function quoteIn(uint256 n) external view returns (uint256 price) {
        uint256 y = balance(n);
        uint256 x = reserve;
        require(x > 0 && y > 0);
        assembly ("memory-safe") {
            if gt(n, div(not(0), 997)) { revert(0, 0) }
            let net := mul(n, 997)
            if gt(net, div(not(0), y)) { revert(0, 0) }
            if gt(x, div(sub(not(0), net), 1000)) { revert(0, 0) }
            price := div(mul(net, y), add(mul(x, 1000), net))
        }
    }

    function quoteOut(uint256 n) external view returns (uint256 price) {
        uint256 y = balance(n);
        uint256 x = reserve;
        require(x > 0 && n < y);
        assembly ("memory-safe") {
            // n > 0, so the product and its prefix both fit iff x <= floor(MAX/1000/n).
            if gt(x, div(div(not(0), 1000), n)) { revert(0, 0) }
            let delta := sub(y, n)
            if gt(delta, div(not(0), 997)) { revert(0, 0) }
            // The denominator is at least 997, so incrementing the quotient is safe.
            price := add(div(mul(mul(x, n), 1000), mul(delta, 997)), 1)
        }
    }
}
