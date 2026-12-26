// SPDX-License-Identifier: MIT
pragma solidity ^0.5.0;
interface IToken { function transfer(address, uint256) external returns (bool); function balanceOf(address) external view returns (uint256); }
contract Pair {
    address public token0;
    address public token1;
    uint112 private reserve0;
    uint112 private reserve1;
    uint256 private unlocked = 1;
    modifier lock() { require(unlocked == 1, "LOCKED"); unlocked = 0; _; unlocked = 1; }
    constructor(address a, address b) public { token0 = a; token1 = b; }
    function reserves() external view returns (uint112, uint112) { return (reserve0, reserve1); }
    function sync() external lock {
        uint256 a = IToken(token0).balanceOf(address(this));
        uint256 b = IToken(token1).balanceOf(address(this));
        require(a < 2**112 && b < 2**112, "OVERFLOW");
        reserve0 = uint112(a); reserve1 = uint112(b);
    }
    function skim(address to) external lock {
        uint256 r = reserve0;
        uint256 a = IToken(token0).balanceOf(address(this));
        require(a >= r, "low"); require(IToken(token0).transfer(to, a - r), "out");
        uint256 q = reserve1;
        uint256 b = IToken(token1).balanceOf(address(this));
        require(b >= q, "low"); require(IToken(token1).transfer(to, b - q), "out");
        require(reserve0 == r, "moved");
    }
}
