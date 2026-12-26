# SPDX-License-Identifier: MIT
# pragma version ~=0.4.0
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
    done: bool = raw_call(msg.sender, b"", value=amount, revert_on_failure=False)
    assert done, "refused"
    log Taken(who=msg.sender, amount=amount)


@internal
def put(who: address, amount: uint256):
    self.paid[who] += amount
    log Paid(who=who, amount=amount)
