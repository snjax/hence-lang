# SPDX-License-Identifier: MIT
# @version ^0.3.7
"""
@notice The same positions as in Packed.sol. Vyper gives every field a storage slot of its own.
"""
struct Position:
    amount: uint128
    since: uint64
    rate: uint32
    open: bool

owner: public(address)
opened: public(uint96)
positions: public(HashMap[address, Position])


@external
def __init__():
    self.owner = msg.sender


@external
def open(amount: uint128, rate: uint32):
    assert not self.positions[msg.sender].open, "open"
    assert amount > 0, "zero"
    self.positions[msg.sender] = Position({amount: amount, since: convert(block.timestamp, uint64), rate: rate, open: True})
    self.opened += 1


@external
def add(amount: uint128):
    assert self.positions[msg.sender].open, "closed"
    self.positions[msg.sender].amount += amount


@external
def setRate(who: address, rate: uint32):
    assert msg.sender == self.owner, "owner"
    assert self.positions[who].open, "closed"
    self.positions[who].rate = rate


@external
def close() -> uint128:
    assert self.positions[msg.sender].open, "closed"
    amount: uint128 = self.positions[msg.sender].amount
    self.positions[msg.sender] = empty(Position)
    self.opened -= 1
    return amount
