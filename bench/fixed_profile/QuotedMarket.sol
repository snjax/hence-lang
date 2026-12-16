// SPDX-License-Identifier: MIT
pragma solidity >=0.8.30;

contract QuotedMarket {
    address private coinX;
    address private coinY;
    uint256 transient private locked;

    constructor(address first, address second) {
        require(first != second);
        coinX = first;
        coinY = second;
    }

    modifier guarded() {
        require(locked == 0);
        locked = 1;
        _;
        locked = 0;
    }

    function balance(address asset) private view returns (uint256 result) {
        assembly ("memory-safe") {
            mstore(0, 0x70a08231) // balanceOf(address)
            mstore(32, address())
            let ok := staticcall(gas(), asset, 28, 36, 0, 32)
            if iszero(and(ok, eq(returndatasize(), 32))) { revert(0, 0) }
            result := mload(0)
        }
    }

    function pull(address asset, uint256 n) private {
        assembly ("memory-safe") {
            let p := mload(64)
            mstore(p, 0x23b872dd) // transferFrom(address,address,uint256)
            mstore(add(p, 32), caller())
            mstore(add(p, 64), address())
            mstore(add(p, 96), n)
            let ok := call(gas(), asset, 0, add(p, 28), 100, 0, 32)
            if iszero(and(ok, and(eq(returndatasize(), 32), eq(mload(0), 1)))) { revert(0, 0) }
        }
    }

    function pay(address asset, uint256 n) private {
        assembly ("memory-safe") {
            let p := mload(64)
            mstore(p, 0xa9059cbb) // transfer(address,uint256)
            mstore(add(p, 32), caller())
            mstore(add(p, 64), n)
            let ok := call(gas(), asset, 0, add(p, 28), 68, 0, 32)
            if iszero(and(ok, and(eq(returndatasize(), 32), eq(mload(0), 1)))) { revert(0, 0) }
        }
    }

    function price(uint256 x, uint256 y, uint256 received) private pure returns (uint256 amount) {
        // Both products and the denominator must fit. A quote can return zero.
        assembly ("memory-safe") {
            if gt(received, div(not(0), 997)) { revert(0, 0) }
            let net := mul(received, 997)
            let top := mul(net, y)
            if iszero(or(iszero(y), eq(div(top, y), net))) { revert(0, 0) }
            if gt(x, div(sub(not(0), net), 1000)) { revert(0, 0) }
            amount := div(top, add(mul(x, 1000), net))
        }
    }

    function quote(address input, address output, uint256 n) private view returns (uint256) {
        require(locked == 0);
        uint256 first = balance(input);
        require(first != 0);
        uint256 reserve = balance(output);
        return price(first, reserve, n);
    }

    function sell(address input, address output, uint256 n, uint256 minimum) private {
        uint256 first = balance(input);
        require(first != 0);
        uint256 reserve = balance(output);
        pull(input, n);
        uint256 last = balance(input);
        require(last >= first);
        unchecked {
            uint256 amount = price(first, reserve, last - first);
            require(amount != 0 && amount >= minimum);
            pay(output, amount);
        }
    }

    function quoteX(uint256 n) external view returns (uint256) { return quote(coinX, coinY, n); }
    function quoteY(uint256 n) external view returns (uint256) { return quote(coinY, coinX, n); }
    function sellX(uint256 n, uint256 minY) external guarded { sell(coinX, coinY, n, minY); }
    function sellY(uint256 n, uint256 minX) external guarded { sell(coinY, coinX, n, minX); }
}
