// SPDX-License-Identifier: MIT
pragma solidity >=0.8.30;

contract LiquidityMarket {
    address private coinX;
    address private coinY;
    address private shares;
    uint256 private supply;
    uint256 transient private locked;

    constructor(address first, address second, address lp) {
        require(first != second && first != lp && second != lp);
        coinX = first;
        coinY = second;
        shares = lp;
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

    function capacity(address asset) private view returns (uint256 result) {
        assembly ("memory-safe") {
            mstore(0, 0x18160ddd) // totalSupply()
            let ok := staticcall(gas(), asset, 28, 4, 0, 32)
            if iszero(and(ok, eq(returndatasize(), 32))) { revert(0, 0) }
            result := mload(0)
        }
    }

    function totalShares() external view returns (uint256) {
        require(locked == 0);
        return supply;
    }

    function issue(uint256 ax, uint256 ay, uint256 minted, uint256 issued) private {
        pull(coinX, ax);
        pull(coinY, ay);
        pay(shares, minted);
        unchecked {
            uint256 next = issued + minted;
            require(next >= issued);
            supply = next;
        }
    }

    function seed(uint256 ax, uint256 ay) external guarded {
        require(supply == 0 && ax != 0 && ay != 0);
        uint256 inventory = balance(shares);
        require(inventory == capacity(shares));
        issue(ax, ay, ax, 0);
    }

    // Both callers guarantee n > 0 and issued > 0. Incrementing the
    // quotient is safe when the remainder is nonzero.
    function portion(uint256 n, uint256 poolBalance, uint256 issued, bool up) private pure returns (uint256 amount) {
        assembly ("memory-safe") {
            let top := mul(n, poolBalance)
            if iszero(eq(div(top, n), poolBalance)) { revert(0, 0) }
            amount := add(div(top, issued), and(up, iszero(iszero(mod(top, issued)))))
        }
    }

    function addLiquidity(uint256 minted, uint256 maxX, uint256 maxY) external guarded {
        uint256 issued = supply;
        require(issued != 0 && minted != 0);
        uint256 x = balance(coinX);
        uint256 y = balance(coinY);
        uint256 ax = portion(minted, x, issued, true);
        uint256 ay = portion(minted, y, issued, true);
        require(ax <= maxX && ay <= maxY);
        issue(ax, ay, minted, issued);
    }

    function removeLiquidity(uint256 burned, uint256 minX, uint256 minY) external guarded {
        uint256 issued = supply;
        require(burned != 0 && burned <= issued);
        uint256 x = balance(coinX);
        uint256 y = balance(coinY);
        uint256 ax = portion(burned, x, issued, false);
        uint256 ay = portion(burned, y, issued, false);
        require(ax != 0 && ay != 0 && ax >= minX && ay >= minY);
        pull(shares, burned);
        pay(coinX, ax);
        pay(coinY, ay);
        unchecked { supply = issued - burned; }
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
