// SPDX-License-Identifier: MIT
pragma solidity >=0.8.30;

contract Deposits {
    address private token;
    uint256 private total;
    uint256 transient private locked;

    constructor(address asset) { token = asset; }

    function deposited() external view returns (uint256) {
        require(locked == 0);
        return total;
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
        unchecked {
            uint256 prior = total;
            uint256 next = prior + n;
            require(next >= prior);
            total = next;
        }
        locked = 0;
    }
}
