// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract Token {
    uint256 public totalSupply;
    uint256[2**160] private balances;
    mapping(address => mapping(address => uint256)) private limits;

    event Approval(address indexed owner, address indexed spender, uint256 value);
    event Transfer(address indexed from, address indexed to, uint256 value);

    constructor(uint256 initial) {
        totalSupply = initial;
        balances[uint160(msg.sender)] = initial;
    }

    function balanceOf(address owner) external view returns (uint256) {
        return balances[uint160(owner)];
    }

    function allowance(address owner, address spender) external view returns (uint256) {
        return limits[owner][spender];
    }

    function approve(address spender, uint256 value) external returns (bool) {
        limits[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
        return true;
    }

    function move(address owner, address dst, uint256 value) private returns (bool) {
        if (value != 0) {
            uint256 funds = balances[uint160(owner)];
            require(funds >= value);
            // Debit first for self-transfers. Total supply bounds the credit.
            if (owner != dst) {
                unchecked {
                    balances[uint160(owner)] = funds - value;
                    balances[uint160(dst)] += value;
                }
            }
        }
        emit Transfer(owner, dst, value);
        return true;
    }

    function transfer(address dst, uint256 value) external returns (bool) {
        return move(msg.sender, dst, value);
    }

    function transferFrom(address owner, address dst, uint256 value) external returns (bool) {
        if (value != 0) {
            uint256 permitted = limits[owner][msg.sender];
            require(permitted >= value);
            if (permitted != type(uint256).max) {
                unchecked { limits[owner][msg.sender] = permitted - value; }
            }
        }
        return move(owner, dst, value);
    }
}
