# SPDX-License-Identifier: MIT
# pragma version ~=0.4.0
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


@deploy
def __init__():
    self.has[empty(bytes32)][msg.sender] = True


@external
def grant(role: bytes32, who: address):
    assert self.has[empty(bytes32)][msg.sender], "admin"
    if not self.has[role][who]:
        self.has[role][who] = True
        log Granted(role=role, who=who)


@external
def revoke(role: bytes32, who: address):
    assert self.has[empty(bytes32)][msg.sender], "admin"
    self.has[role][who] = False
    log Revoked(role=role, who=who)


@external
def mint(to: address, amount: uint256):
    assert self.has[MINTER][msg.sender], "minter"
    self.supply += amount
    self.held[to] += amount


@external
@view
def isMinter(who: address) -> bool:
    return self.has[MINTER][who]
