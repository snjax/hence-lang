// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// Pays out a token. It writes before the call and has no lock.
contract Till {
    address public token;
    mapping(address => uint256) public owed;

    constructor(address token_, uint256 amount) {
        token = token_;
        owed[msg.sender] = amount;
    }

    function move(address to, uint256 amount) external {
        require(owed[msg.sender] >= amount, "owed");
        unchecked { owed[msg.sender] -= amount; }
        owed[to] += amount;
    }

    function take(uint256 amount) external {
        require(owed[msg.sender] >= amount, "owed");
        unchecked { owed[msg.sender] -= amount; }
        require(_send(token, msg.sender, amount), "refused");
        require(_held(token) > 0, "empty");
    }

    function _send(address token_, address to, uint256 amount) private returns (bool done) {
        assembly {
            mstore(0, 0xa9059cbb00000000000000000000000000000000000000000000000000000000)
            mstore(4, to)
            mstore(36, amount)
            if iszero(call(gas(), token_, 0, 0, 68, 0, 32)) { revert(0, 0) }
            if lt(returndatasize(), 32) { revert(0, 0) }
            done := mload(0)
            if gt(done, 1) { revert(0, 0) }
            mstore(36, 0)
        }
    }

    function _held(address token_) private view returns (uint256 n) {
        assembly {
            mstore(0, 0x70a0823100000000000000000000000000000000000000000000000000000000)
            mstore(4, address())
            if iszero(staticcall(gas(), token_, 0, 36, 0, 32)) { revert(0, 0) }
            if lt(returndatasize(), 32) { revert(0, 0) }
            n := mload(0)
        }
    }
}
