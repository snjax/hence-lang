# SPDX-License-Identifier: MIT
# @version ^0.2.16
"""
@notice An owner who can hand over, a fee fixed at creation, and three phases: 0 open, 1 paused, 2 closed.
"""
fee: public(uint256)
owner: public(address)
next: public(address)
phase: public(uint256)


@internal
@view
def only_owner(who: address):
    assert who == self.owner, "owner"


@external
def __init__(fee_: uint256):
    assert fee_ <= 10000, "fee"
    self.fee = fee_
    self.owner = msg.sender


@external
def offer(to: address):
    self.only_owner(msg.sender)
    self.next = to


@external
def accept():
    assert msg.sender == self.next, "next"
    self.owner = self.next
    self.next = empty(address)


@external
def pause():
    self.only_owner(msg.sender)
    assert self.phase == 0, "phase"
    self.phase = 1


@external
def resume():
    self.only_owner(msg.sender)
    assert self.phase == 1, "phase"
    self.phase = 0


@external
def close():
    self.only_owner(msg.sender)
    self.phase = 2


@external
@view
def charge(amount: uint256) -> uint256:
    assert self.phase == 0, "phase"
    return amount * self.fee / 10000
