// SPDX-License-Identifier: MIT
pragma solidity >=0.8.30;

contract Portfolio {
    address private counter;
    address private token;
    uint256 private last;
    uint256 transient private locked;

    constructor(address source, address asset) {
        counter = source;
        token = asset;
    }

    function index() external view returns (uint256 value) {
        require(locked == 0);
        address source = counter;
        assembly ("memory-safe") {
            mstore(0, 0x06661abd) // count()
            let ok := staticcall(gas(), source, 28, 4, 0, 32)
            if iszero(and(ok, eq(returndatasize(), 32))) { revert(0, 0) }
            value := mload(0)
        }
    }

    function cash() external view returns (uint256 value) {
        require(locked == 0);
        address asset = token;
        assembly ("memory-safe") {
            mstore(0, 0x70a08231) // balanceOf(address)
            mstore(32, address())
            let ok := staticcall(gas(), asset, 28, 36, 0, 32)
            if iszero(and(ok, eq(returndatasize(), 32))) { revert(0, 0) }
            value := mload(0)
        }
    }

    function deposit(uint256 n) external {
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
}
