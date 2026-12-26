// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

// As ../plain, but both halves of a word are changed by one addition, and each call reads a word once.
// Every position is bounded by the totals, which never exceed 3000 and 1000. The invariant keeps owed * 3 <= locked * 2.
contract LoanBook {
    uint256 private constant LOW = type(uint128).max;
    mapping(address => uint256) private positions;      // locked | owed << 128
    uint256 private totals = 1000;                      // cash | deposits << 128

    function available() external view returns (uint256) { return totals & LOW; }
    function collateralOf(address who) external view returns (uint256) { return positions[who] & LOW; }
    function debtOf(address who) external view returns (uint256) { return positions[who] >> 128; }

    function pledge(uint256 n) external {
        unchecked {
            uint256 all = totals;
            require(n <= 3000 - (all >> 128));
            totals = all + (n << 128);
            positions[msg.sender] += n;
        }
    }

    function draw(uint256 n) external {
        unchecked {
            uint256 p = positions[msg.sender];
            uint256 all = totals;
            require(n <= (p & LOW) * 2 / 3 - (p >> 128));
            require(n <= all & LOW);
            positions[msg.sender] = p + (n << 128);
            totals = all - n;
        }
    }

    function repay(uint256 n) external {
        unchecked {
            uint256 p = positions[msg.sender];
            require(n <= p >> 128);
            positions[msg.sender] = p - (n << 128);
            totals += n;
        }
    }

    function release(uint256 n) external {
        unchecked {
            uint256 p = positions[msg.sender];
            uint256 locked = p & LOW;
            require(n <= locked);
            require((p >> 128) * 3 <= (locked - n) * 2);
            positions[msg.sender] = p - n;
            totals -= n << 128;
        }
    }
}
