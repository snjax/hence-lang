# SPDX-License-Identifier: MIT
# pragma version ~=0.4.0
"""
@notice Choices whose two ways go on in the same code: a fee by the amount, a first member who starts the clock, and a clock
        that may stand still.
"""
event Joined:
    who: indexed(address)
    made: uint256
    fee: uint256

shares: public(HashMap[address, uint256])
total: public(uint256)
fees: public(uint256)
members: public(uint256)
last: public(uint256)
age: public(uint256)


@external
def join(amount: uint256) -> uint256:
    fee: uint256 = 10
    if amount > 1000:
        fee = amount // 100
    if self.total == 0:
        fee += 5
        self.last = block.timestamp
    assert amount > fee, "fee"
    made: uint256 = amount - fee
    if block.timestamp != self.last:
        self.age += block.timestamp - self.last
        self.last = block.timestamp
    if self.shares[msg.sender] == 0:
        self.members += 1
    self.fees += fee
    self.total += made
    self.shares[msg.sender] += made
    log Joined(who=msg.sender, made=made, fee=fee)
    return made
