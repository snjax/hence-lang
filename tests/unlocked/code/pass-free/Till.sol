// SPDX-License-Identifier: MIT
pragma solidity ^0.8.4;

/// Takes ether, and everybody can send it on to the sink. It writes nothing before that, so a static call gets as far as the payment.
contract Till {
    address public sink;
    uint256 public sent;

    constructor(address sink_) {
        sink = sink_;
    }

    receive() external payable {}

    function pass(uint256 amount) external {
        require(_deposit(sink, amount / 2 * 2), "refused");
    }

    function _deposit(address sink_, uint256 amount) private returns (bool done) {
        assembly {
            mstore(0, 0xd0e30db000000000000000000000000000000000000000000000000000000000)
            if iszero(call(gas(), sink_, amount, 0, 4, 0, 32)) { revert(0, 0) }
            if lt(returndatasize(), 32) { revert(0, 0) }
            done := mload(0)
            if gt(done, 1) { revert(0, 0) }
        }
    }
}
