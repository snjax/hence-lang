# SPDX-License-Identifier: MIT
# pragma version ~=0.4.0
"""
@notice Everybody has a counter of his own, and there is one for all together.
"""
event Bumped:
    who: indexed(address)
    by: uint256

count: public(HashMap[address, uint256])
total: public(uint256)


@external
def bump(by: uint256) -> uint256:
    assert by > 0, "zero"
    self.total += by
    self.count[msg.sender] += by
    log Bumped(who=msg.sender, by=by)
    return self.count[msg.sender]


@external
def clear():
    self.total -= self.count[msg.sender]
    self.count[msg.sender] = 0
