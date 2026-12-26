// SPDX-License-Identifier: MIT
pragma solidity ^0.6.12;

// What older libraries write around a call of a token: is a contract there, a reason of its own for each way to fail,
// a token without an answer. And an address that another contract has answered, and a product of a difference.

interface Token {
    function balanceOf(address owner) external view returns (uint256);
    function transfer(address to, uint256 amount) external returns (bool);
}

interface Mover {
    function move(address token) external returns (Token);
}

contract Sweep {
    address public owner;
    Token public token;
    Mover public mover;
    uint256 public last;

    constructor(Token token_, Mover mover_) public {
        owner = msg.sender;
        token = token_;
        mover = mover_;
    }

    function there(address a) internal view returns (bool) {
        bytes32 hash;
        assembly { hash := extcodehash(a) }
        return hash != 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470 && hash != 0x0;
    }

    function sweep(uint256 amount) external {
        require(msg.sender == owner, "only the owner");
        require(there(address(token)), "no contract is there");
        (bool ok, bytes memory answer) = address(token).call(abi.encodeWithSelector(token.transfer.selector, owner, amount));
        require(ok, "the transfer has failed");
        if (answer.length > 0) require(abi.decode(answer, (bool)), "the token has answered false to this transfer");
    }

    function change() external {
        require(msg.sender == owner, "only the owner");
        uint256 held = token.balanceOf(address(this));
        Token next = mover.move(address(token));
        require(next.balanceOf(address(this)) == held, "another balance");
        token = next;
        last = block.timestamp;
    }

    function due(uint256 to) external view returns (uint256) {
        require(to >= last, "too early");
        if (to == last) return 0;
        uint256 d = to-last;
        uint256 x = d*10;
        require(x/d == 10, "too long");
        return x;
    }
}
