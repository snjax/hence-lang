// SPDX-License-Identifier: MIT
pragma solidity >=0.5.0 <0.8.0;

/// One text in storage, short or long.
contract Text {
    string public text;

    event Said(address indexed who, string text);

    function say(string calldata what) external {
        require(bytes(what).length <= 64, "long");
        text = what;
        emit Said(msg.sender, what);
    }

    function size() external view returns (uint256) {
        return bytes(text).length;
    }

    function same(string calldata what) external view returns (bool) {
        return keccak256(bytes(what)) == keccak256(bytes(text));
    }
}
