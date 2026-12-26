// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// Pays out a token. If the token reverts, it leaves out the first byte of its reason.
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
    }

    function _send(address token_, address to, uint256 amount) private returns (bool done) {
        assembly {
            mstore(0, 0xa9059cbb00000000000000000000000000000000000000000000000000000000)
            mstore(4, to)
            mstore(36, amount)
            if iszero(call(gas(), token_, 0, 0, 68, 0, 32)) {
                returndatacopy(0, 0, returndatasize())
                if returndatasize() { revert(1, sub(returndatasize(), 1)) }
                revert(0, 0)
            }
            if lt(returndatasize(), 32) { revert(0, 0) }
            done := mload(0)
            if gt(done, 1) { revert(0, 0) }
            mstore(36, 0)
        }
    }
}
