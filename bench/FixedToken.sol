// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract FixedToken {
    error ERC20InsufficientBalance(address sender, uint256 balance, uint256 needed);
    error ERC20InsufficientAllowance(address spender, uint256 allowance, uint256 needed);
    error ERC20InvalidSender(address sender);
    error ERC20InvalidReceiver(address receiver);
    error ERC20InvalidApprover(address approver);
    error ERC20InvalidSpender(address spender);

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    string public constant name = "Formal Token";
    string public constant symbol = "FMT";
    uint8 public constant decimals = 18;
    uint256 public constant totalSupply = 1e24;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    constructor() {
        if (msg.sender == address(0)) revert ERC20InvalidReceiver(msg.sender);
        balanceOf[msg.sender] = totalSupply;
        emit Transfer(address(0), msg.sender, totalSupply);
    }

    function approve(address spender, uint256 value) external returns (bool) {
        if (msg.sender == address(0)) revert ERC20InvalidApprover(msg.sender);
        if (spender == address(0)) revert ERC20InvalidSpender(spender);
        allowance[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
        return true;
    }

    function transfer(address to, uint256 value) external returns (bool) {
        if (msg.sender == address(0)) revert ERC20InvalidSender(msg.sender);
        return move(msg.sender, to, value);
    }

    function transferFrom(address owner, address to, uint256 value) external returns (bool) {
        if (value == 0) {
            if (owner == address(0)) revert ERC20InvalidApprover(owner);
            if (msg.sender == address(0)) revert ERC20InvalidSpender(msg.sender);
        } else {
            uint256 allowed = allowance[owner][msg.sender];
            if (allowed < value) revert ERC20InsufficientAllowance(msg.sender, allowed, value);
            if (allowed != type(uint256).max) {
                unchecked { allowance[owner][msg.sender] = allowed - value; }
            }
        }
        return move(owner, to, value);
    }

    function move(address owner, address to, uint256 value) private returns (bool) {
        if (to == address(0)) revert ERC20InvalidReceiver(to);
        if (value != 0) {
            uint256 funds = balanceOf[owner];
            if (value > funds) revert ERC20InsufficientBalance(owner, funds, value);
            if (owner != to) {
                unchecked {
                    balanceOf[owner] = funds - value;
                    balanceOf[to] += value;
                }
            }
        }
        emit Transfer(owner, to, value);
        return true;
    }
}
