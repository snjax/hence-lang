// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

import {IERC20Metadata} from "./vendor/OpenZeppelin/contracts/token/ERC20/extensions/IERC20Metadata.sol";
import {IERC20Errors} from "./vendor/OpenZeppelin/contracts/interfaces/draft-IERC6093.sol";
import {Params} from "./Params.sol";

contract Candidate is IERC20Metadata, IERC20Errors {
    mapping(address => uint256) private balances;
    mapping(address => mapping(address => uint256)) private allowances;

    constructor() {
        if (msg.sender == address(0)) revert ERC20InvalidReceiver(address(0));
        balances[msg.sender] = Params.SUPPLY;
        emit Transfer(address(0), msg.sender, Params.SUPPLY);
    }

    function name() external view returns (string memory) { return Params.NAME; }
    function symbol() external view returns (string memory) { return Params.SYMBOL; }
    function decimals() external view returns (uint8) { return Params.DECIMALS; }
    function totalSupply() external view returns (uint256) { return Params.SUPPLY; }

    function balanceOf(address account) external view returns (uint256) {
        return balances[account];
    }

    function allowance(address owner, address spender) external view returns (uint256) {
        return allowances[owner][spender];
    }

    function approve(address spender, uint256 value) external returns (bool) {
        if (msg.sender == address(0)) revert ERC20InvalidApprover(address(0));
        if (spender == address(0)) revert ERC20InvalidSpender(address(0));
        allowances[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
        return true;
    }

    function transfer(address to, uint256 value) external returns (bool) {
        if (msg.sender == address(0)) revert ERC20InvalidSender(address(0));
        return move(msg.sender, to, value);
    }

    function transferFrom(address from, address to, uint256 value) external returns (bool) {
        // У нулевого владельца или получателя разрешения лимит всегда нулевой.
        if (value == 0) {
            if (from == address(0)) revert ERC20InvalidApprover(address(0));
            if (msg.sender == address(0)) revert ERC20InvalidSpender(address(0));
        } else {
            uint256 limit = allowances[from][msg.sender];
            if (limit != type(uint256).max) {
                if (value > limit) revert ERC20InsufficientAllowance(msg.sender, limit, value);
                unchecked { allowances[from][msg.sender] = limit - value; }
            }
        }
        return move(from, to, value);
    }

    function move(address from, address to, uint256 value) private returns (bool) {
        if (to == address(0)) revert ERC20InvalidReceiver(address(0));
        if (value != 0) {
            uint256 funds = balances[from];
            if (value > funds) {
                revert ERC20InsufficientBalance(from, funds, value);
            }
            // При совпадении адресов проверка средств обязательна.
            if (from != to) {
                // Сумма балансов постоянна и помещается в uint256.
                assembly ("memory-safe") {
                    mstore(0x20, balances.slot)
                    mstore(0, from)
                    sstore(keccak256(0, 0x40), sub(funds, value))
                    mstore(0, to)
                    let dest := keccak256(0, 0x40)
                    sstore(dest, add(sload(dest), value))
                }
            }
        }
        emit Transfer(from, to, value);
        return true;
    }
}
