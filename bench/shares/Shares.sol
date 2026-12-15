// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Shares {
    uint256 private total;
    mapping(address => uint256) private balances;

    function totalSupply() external view returns (uint256) {
        return total;
    }

    function balanceOf(address owner) external view returns (uint256) {
        return balances[owner];
    }

    function joinPool(uint256 n) external {
        unchecked {
            uint256 next = total + n;
            require(next >= n);
            total = next;
            balances[msg.sender] += n;
        }
    }

    function leavePool(uint256 n) external {
        uint256 funds = balances[msg.sender];
        require(n <= funds);
        unchecked {
            balances[msg.sender] = funds - n;
            total -= n;
        }
    }

    function send(address dst, uint256 n) external {
        uint256 funds = balances[msg.sender];
        require(n <= funds);
        unchecked {
            balances[msg.sender] = funds - n;
            balances[dst] += n;
        }
    }
}
