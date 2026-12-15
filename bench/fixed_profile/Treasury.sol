// SPDX-License-Identifier: MIT
pragma solidity >=0.8.30;

contract Treasury {
    address private token;
    address private manager;
    uint256 private last;
    uint256 transient private locked;

    constructor(address asset) { token = asset; manager = msg.sender; }

    function stored() external view returns (uint256) {
        require(locked == 0);
        return last;
    }

    function fund(uint256 n) external {
        require(locked == 0);
        locked = 1;
        address asset = token;
        assembly ("memory-safe") {
            let p := mload(64)
            mstore(p, 0x23b872dd) // transferFrom(address,address,uint256)
            mstore(add(p, 32), caller())
            mstore(add(p, 64), address())
            mstore(add(p, 96), n)
            let ok := call(gas(), asset, 0, add(p, 28), 100, 0, 32)
            if iszero(and(ok, and(eq(returndatasize(), 32), eq(mload(0), 1)))) { revert(0, 0) }
        }
        last = n;
        locked = 0;
    }

    function payout(address dst, uint256 n) private {
        require(locked == 0);
        locked = 1;
        require(msg.sender == manager);
        address asset = token;
        assembly ("memory-safe") {
            let p := mload(64)
            mstore(p, 0xa9059cbb) // transfer(address,uint256)
            mstore(add(p, 32), dst)
            mstore(add(p, 64), n)
            let ok := call(gas(), asset, 0, add(p, 28), 68, 0, 32)
            if iszero(and(ok, and(eq(returndatasize(), 32), eq(mload(0), 1)))) { revert(0, 0) }
        }
        locked = 0;
    }

    function withdraw(uint256 n) external { payout(msg.sender, n); }

    function pay(address dst, uint256 n) external { payout(dst, n); }
}
