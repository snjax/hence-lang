# SPDX-License-Identifier: MIT
# pragma version ~=0.4.0
"""
@notice Two numbers and nothing else: a sum, and the last number that was added to it.
"""
total: public(uint256)
last: public(uint256)


@external
def put(x: uint256) -> uint256:
    assert x > 0, "zero"
    self.total += x
    self.last = x
    return self.total


@external
def undo():
    self.total -= self.last
    self.last = 0
