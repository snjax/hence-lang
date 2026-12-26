// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract LoanBook {
    // Every position is bounded by the totals, which never exceed 3000 and 1000.
    struct Position { uint128 locked; uint128 owed; }
    mapping(address => Position) private positions;
    uint128 private deposits;
    uint128 private cash = 1000;
    function available() external view returns (uint256) { return cash; }

    function collateralOf(address who) external view returns (uint256) { return positions[who].locked; }
    function debtOf(address who) external view returns (uint256) { return positions[who].owed; }

    function pledge(uint256 n) external {
        unchecked {
            require(n <= 3000 - deposits);
            deposits += uint128(n);
            positions[msg.sender].locked += uint128(n);
        }
    }

    function draw(uint256 n) external {
        Position storage p = positions[msg.sender];
        unchecked {
            require(n <= p.locked * 2 / 3 - p.owed && n <= cash);
            p.owed += uint128(n);
            cash -= uint128(n);
        }
    }

    function repay(uint256 n) external {
        Position storage p = positions[msg.sender];
        unchecked {
            require(n <= p.owed);
            p.owed -= uint128(n);
            cash += uint128(n);
        }
    }

    function release(uint256 n) external {
        Position storage p = positions[msg.sender];
        unchecked {
            require(n <= p.locked && p.owed * 3 <= (p.locked - n) * 2);
            p.locked -= uint128(n);
            deposits -= uint128(n);
        }
    }
}
