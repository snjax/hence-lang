// SPDX-License-Identifier: MIT
pragma solidity >=0.8.30;

contract Product {
    address private coinX;
    address private coinY;
    uint256 private x;
    uint256 private y;
    uint256 transient private locked;

    constructor(address first, address second) {
        coinX = first;
        coinY = second;
    }

    modifier guarded() {
        require(locked == 0);
        locked = 1;
        _;
        locked = 0;
    }

    function reserveX() external view returns (uint256) { require(locked == 0); return x; }
    function reserveY() external view returns (uint256) { require(locked == 0); return y; }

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

    function checkedAdd(uint256 a, uint256 b) private pure returns (uint256 c) {
        unchecked { c = a + b; }
        require(c >= a);
    }

    function supply(uint256 ax, uint256 ay) external guarded {
        pull(coinX, ax);
        pull(coinY, ay);
        uint256 nextX = checkedAdd(x, ax);
        uint256 nextY = checkedAdd(y, ay);
        x = nextX;
        y = nextY;
    }

    function sell(bool fromX, uint256 n, uint256 minimum)
        private returns (uint256 next, uint256 left)
    {
        unchecked {
            next = checkedAdd(fromX ? x : y, n);
            uint256 b = fromX ? y : x;
            uint256 top = n * b;
            require((n == 0 || top / n == b) && next != 0);
            uint256 out = top / next;
            require(out != 0 && out >= minimum);
            pull(fromX ? coinX : coinY, n);
            pay(fromX ? coinY : coinX, out);
            require(b >= out);
            left = b - out;
        }
    }

    function sellX(uint256 dx, uint256 minY) external guarded {
        (x, y) = sell(true, dx, minY);
    }

    function sellY(uint256 dy, uint256 minX) external guarded {
        (y, x) = sell(false, dy, minX);
    }
}
