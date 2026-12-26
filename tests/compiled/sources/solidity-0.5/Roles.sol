// SPDX-License-Identifier: MIT
pragma solidity >=0.5.0 <0.8.0;

/// Who may do what stands under the hash of the name of a role, as in AccessControl. The optimiser computes the first of the two
/// hashes of has[MINTER][who] itself, and the code has only its result.
contract Roles {
    bytes32 constant MINTER = keccak256("MINTER");

    mapping(bytes32 => mapping(address => bool)) public has;
    mapping(address => uint256) public held;
    uint256 public supply;

    event Granted(bytes32 indexed role, address indexed who);
    event Revoked(bytes32 indexed role, address indexed who);

    constructor() public {
        has[0][msg.sender] = true;
    }

    function grant(bytes32 role, address who) external {
        require(has[0][msg.sender], "admin");
        if (!has[role][who]) {
            has[role][who] = true;
            emit Granted(role, who);
        }
    }

    function revoke(bytes32 role, address who) external {
        require(has[0][msg.sender], "admin");
        has[role][who] = false;
        emit Revoked(role, who);
    }

    function mint(address to, uint256 amount) external {
        require(has[MINTER][msg.sender], "minter");
        uint256 sum = supply + amount;
        require(sum >= amount, "overflow");
        supply = sum;
        held[to] += amount;
    }

    function isMinter(address who) external view returns (bool) {
        return has[MINTER][who];
    }
}
