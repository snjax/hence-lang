// SPDX-License-Identifier: MIT
pragma solidity >=0.5.0 <0.8.0;

/// Loops without a hint: counted ones, one inside of another, and some that halve or take away.
contract Loops {
    function times(uint256 a, uint256 n) public pure returns (uint256 s) {
        require(a <= 1e18 && n <= 100);
        for (uint256 i = 0; i < n; i++) s += a;
    }

    function gauss(uint256 n) public pure returns (uint256 s) {
        require(n <= 1000);
        for (uint256 i = 1; i <= n; i++) s += i;
    }

    function nested(uint256 a, uint256 n, uint256 m) public pure returns (uint256 s) {
        require(a <= 1e18 && n <= 50 && m <= 20);
        for (uint256 i = 0; i < n; i++) {
            for (uint256 j = 0; j < m; j++) s += a;
        }
    }

    function grow(uint256 a, uint256 n) public pure returns (uint256 s) {
        require(a <= 1e18 && n <= 60);
        s = a;
        for (uint256 i = 0; i < n; i++) s = s * 2;
    }

    function quotient(uint256 a, uint256 b) public pure returns (uint256 q) {
        require(a <= 5000 && b > 0);
        while (a >= b) {
            a -= b;
            q++;
        }
    }

    function root(uint256 y) public pure returns (uint256 low) {
        require(y <= 2 ** 100);
        uint256 high = 2 ** 51;
        while (high - low > 1) {
            uint256 middle = (low + high) / 2;
            if (middle * middle <= y) low = middle;
            else high = middle;
        }
    }

    function bits(uint256 x) public pure returns (uint256 r) {
        require(x > 0);
        while (x > 1) {
            x = x / 2;
            r++;
        }
    }

    function three(uint256 a, uint256 b, uint256 c) public pure returns (uint256 s) {
        require(a <= 1e18 && b <= 1e18 && c <= 1e18);
        uint256[3] memory xs = [a, b, c];
        for (uint256 i = 0; i < 3; i++) s += xs[i];
    }
}
