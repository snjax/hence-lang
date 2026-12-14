// SPDX-License-Identifier: GPL-3.0-only
pragma solidity 0.8.34;

// Local-only dependencies. Each benchmark runs the same code for these contracts.
interface IExchange {
    function setup(address token) external;
}

contract Registry {
    mapping(address => address) public getExchange;

    function register(address token, address exchange) external {
        require(getExchange[token] == address(0));
        getExchange[token] = exchange;
        IExchange(exchange).setup(token);
    }
}

contract Token {
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    constructor() {
        balanceOf[msg.sender] = 10 ** 28;
    }

    function approve(address spender, uint256 value) external returns (bool) {
        allowance[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
        return true;
    }

    function transferFrom(address from, address to, uint256 value) external returns (bool) {
        allowance[from][msg.sender] -= value;
        return move(from, to, value);
    }

    function transfer(address to, uint256 value) external returns (bool) {
        return move(msg.sender, to, value);
    }

    function move(address from, address to, uint256 value) internal returns (bool) {
        balanceOf[from] -= value;
        balanceOf[to] += value;
        emit Transfer(from, to, value);
        return true;
    }
}
