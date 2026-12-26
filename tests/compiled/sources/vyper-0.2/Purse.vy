# SPDX-License-Identifier: MIT
# @version ^0.2.16
"""
@notice Everybody pays ether in and takes his own out again.
"""
event Paid:
    who: indexed(address)
    amount: uint256

event Taken:
    who: indexed(address)
    amount: uint256

paid: public(HashMap[address, uint256])


@internal
def put(who: address, amount: uint256):
    self.paid[who] += amount
    log Paid(who, amount)


@external
@payable
def __default__():
    self.put(msg.sender, msg.value)


@external
@payable
def pay():
    self.put(msg.sender, msg.value)


@external
def take(amount: uint256):
    assert self.paid[msg.sender] >= amount, "too much"
    self.paid[msg.sender] -= amount
    raw_call(msg.sender, b"", value=amount)
    log Taken(msg.sender, amount)
