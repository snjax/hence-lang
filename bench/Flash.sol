// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

// Fixed addresses, callback phases and return convention of backend/flash.py.
contract Flash {
    uint256 private fees;
    uint256 transient private phase;
    uint256 private constant CLOSED = 1 << 160;

    event Settled(address indexed receiver, uint256 principal, uint256 fee);
    error Underpaid(uint256 received, uint256 required);

    function feesPaid() external view returns (uint256) {
        require(phase == 0);
        return fees;
    }

    function cash() private view returns (uint256 value) {
        assembly ("memory-safe") {
            mstore(0, 0x70a08231)
            mstore(32, 256)
            let ok := staticcall(gas(), 30, 28, 36, 0, 32)
            if or(iszero(ok), lt(returndatasize(), 32)) { revert(0, 0) }
            value := mload(0)
        }
    }

    function invoke(address target, uint256 selector, uint256 x, uint256 y) private {
        assembly ("memory-safe") {
            let p := mload(0x40)
            mstore(p, selector)
            mstore(add(p, 32), x)
            mstore(add(p, 64), y)
            let ok := call(gas(), target, 0, add(p, 28), 68, 0, 32)
            if or(iszero(ok), or(lt(returndatasize(), 32), xor(mload(0), 1))) { revert(0, 0) }
        }
    }

    function repay(uint256 n) external returns (bool) {
        require(msg.sender != address(0) && phase == uint160(msg.sender));
        phase = CLOSED;
        assembly ("memory-safe") {
            let p := mload(0x40)
            mstore(p, 0x23b872dd)
            mstore(add(p, 32), caller())
            mstore(add(p, 64), 256)
            mstore(add(p, 96), n)
            let ok := call(gas(), 30, 0, add(p, 28), 100, 0, 32)
            if or(iszero(ok), or(lt(returndatasize(), 32), xor(mload(0), 1))) { revert(0, 0) }
        }
        phase = uint160(msg.sender);
        return true;
    }

    function loan(address receiver, uint256 principal) external returns (uint256 fee) {
        require(phase == 0);
        phase = CLOSED;
        require(principal > 0);
        uint256 beforeLoan = cash();
        require(principal <= beforeLoan);
        unchecked {
            // Both principal and initial balance are bounded by the same 1e24 supply.
            fee = principal / 1000 + 1;
            uint256 required = beforeLoan + fee;
            invoke(address(30), 0xa9059cbb, uint160(receiver), principal);
            require(receiver != address(0));
            phase = uint160(receiver);
            invoke(receiver, 0xcabcb5e8, principal, fee);
            phase = CLOSED;
            uint256 received = cash();
            if (received < required) revert Underpaid(received, required);
            uint256 total = fees + fee;
            require(total >= fee);
            fees = total;
        }
        emit Settled(receiver, principal, fee);
        phase = 0;
    }
}
