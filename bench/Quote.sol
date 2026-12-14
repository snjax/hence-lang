// SPDX-License-Identifier: MIT
pragma solidity >=0.8.30;

contract Quote {
    function quote(uint256, uint256) external view returns (uint256) {
        // No Solidity code runs after this block. Only the prefix is forwarded.
        assembly {
            calldatacopy(0, 0, 68)
            let ok := staticcall(gas(), 0x2222222222222222222222222222222222222222, 0, 68, 0, 32)
            if iszero(and(ok, gt(returndatasize(), 31))) { revert(0, 0) }
            return(0, 32)
        }
    }
}
