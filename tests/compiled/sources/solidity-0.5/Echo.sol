// SPDX-License-Identifier: MIT
pragma solidity >=0.5.0 <0.8.0;

/// Texts that come in and go out. No storage, so all that happens is copying.
contract Echo {
    function echo(string memory what) public pure returns (string memory) {
        require(bytes(what).length <= 64);
        return what;
    }

    function pick(bool left, string calldata a, string calldata b) external pure returns (string memory) {
        require(bytes(a).length <= 64 && bytes(b).length <= 64);
        if (left) return a;
        return b;
    }
}
