// SPDX-License-Identifier: MIT
pragma solidity >=0.8.30;

contract CountCache {
    uint256 private saved;
    address private counter;
    uint256 transient private locked;

    constructor(address source) { counter = source; }

    function refresh() external {
        require(locked == 0);
        locked = 1;
        address source = counter;
        uint256 value;
        assembly ("memory-safe") {
            mstore(0, 0x06661abd) // count()
            let ok := staticcall(gas(), source, 28, 4, 0, 32)
            if iszero(and(ok, eq(returndatasize(), 32))) { revert(0, 0) }
            value := mload(0)
        }
        saved = value;
        locked = 0;
    }

    function cached() external view returns (uint256) {
        require(locked == 0);
        return saved;
    }
}
