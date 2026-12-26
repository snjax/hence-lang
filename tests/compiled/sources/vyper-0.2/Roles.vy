# SPDX-License-Identifier: MIT
# @version ^0.2.16
"""
@notice Who may do what stands under the hash of the name of a role, as in AccessControl.
"""
event Granted:
    role: indexed(bytes32)
    who: indexed(address)

event Revoked:
    role: indexed(bytes32)
    who: indexed(address)

MINTER: constant(bytes32) = keccak256("MINTER")

has: public(HashMap[bytes32, HashMap[address, bool]])
held: public(HashMap[address, uint256])
supply: public(uint256)


@external
def __init__():
    self.has[EMPTY_BYTES32][msg.sender] = True


@external
def grant(role: bytes32, who: address):
    assert self.has[EMPTY_BYTES32][msg.sender], "admin"
    if not self.has[role][who]:
        self.has[role][who] = True
        log Granted(role, who)


@external
def revoke(role: bytes32, who: address):
    assert self.has[EMPTY_BYTES32][msg.sender], "admin"
    self.has[role][who] = False
    log Revoked(role, who)


@external
def mint(to: address, amount: uint256):
    assert self.has[MINTER][msg.sender], "minter"
    self.supply += amount
    self.held[to] += amount


@external
@view
def isMinter(who: address) -> bool:
    return self.has[MINTER][who]
