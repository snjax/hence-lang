// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

// The contracts around a market or pool. Every compared image runs among the same bytes of these.
contract Token {
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    uint256 public totalSupply;
    address private minter;

    event Transfer(address indexed from, address indexed to, uint256 amount);
    event Approval(address indexed owner, address indexed spender, uint256 amount);

    constructor(uint256 supply) {
        balanceOf[msg.sender] = supply;
        totalSupply = supply;
        minter = msg.sender;
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        emit Approval(msg.sender, spender, amount);
        return true;
    }

    function transfer(address to, uint256 amount) external returns (bool) { return move(msg.sender, to, amount); }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        allowance[from][msg.sender] -= amount;
        return move(from, to, amount);
    }

    function move(address from, address to, uint256 amount) private returns (bool) {
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        emit Transfer(from, to, amount);
        return true;
    }

    function set_minter(address next) external {
        require(msg.sender == minter);
        minter = next;
    }

    function mint(address to, uint256 amount) external returns (bool) {
        require(msg.sender == minter);
        totalSupply += amount;
        balanceOf[to] += amount;
        emit Transfer(address(0), to, amount);
        return true;
    }

    function burnFrom(address from, uint256 amount) external returns (bool) {
        require(msg.sender == minter);
        totalSupply -= amount;
        balanceOf[from] -= amount;
        emit Transfer(from, address(0), amount);
        return true;
    }
}

// Creates one market for each token, whichever code the market has.
contract Markets {
    mapping(address => address) public getExchange;

    function create(address token, bytes memory code) external {
        address market;
        assembly { market := create(0, add(code, 32), mload(code)) }
        require(market != address(0) && getExchange[token] == address(0));
        getExchange[token] = market;
    }
}
