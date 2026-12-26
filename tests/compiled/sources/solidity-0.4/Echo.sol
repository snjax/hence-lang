pragma solidity ^0.4.24;

/// Texts that come in and go out. No storage, so all that happens is copying.
contract Echo {
    function echo(string what) public pure returns (string) {
        require(bytes(what).length <= 64);
        return what;
    }

    function pick(bool left, string a, string b) external pure returns (string) {
        require(bytes(a).length <= 64 && bytes(b).length <= 64);
        if (left) return a;
        return b;
    }
}
