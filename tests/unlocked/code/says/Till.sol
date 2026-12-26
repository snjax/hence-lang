// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// Pays out a token and says why it cannot. One text stands for every call that fails.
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
        (bool sent, bool done) = _send(token, msg.sender, amount);
        require(sent, "no transfer");
        require(done, "refused");
    }

    function _send(address token_, address to, uint256 amount) private returns (bool sent, bool done) {
        assembly {
            mstore(0, 0xa9059cbb00000000000000000000000000000000000000000000000000000000)
            mstore(4, to)
            mstore(36, amount)
            sent := call(gas(), token_, 0, 0, 68, 0, 32)
            sent := and(sent, gt(returndatasize(), 31))
            done := mload(0)
            sent := and(sent, lt(done, 2))
            mstore(36, 0)
        }
    }
}
