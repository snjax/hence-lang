# SPDX-License-Identifier: MIT
# pragma version ~=0.4.0
"""
@notice A list in storage, and loops over it and over a list in the calldata.
"""
items: public(DynArray[uint256, 100])


@external
def push(x: uint256):
    self.items.append(x)


@external
def drop() -> uint256:
    assert len(self.items) > 0, "empty"
    return self.items.pop()


@external
def set(i: uint256, x: uint256):
    self.items[i] = x


@external
def extend(xs: DynArray[uint256, 20]):
    for x: uint256 in xs:
        self.items.append(x)


@external
@view
def size() -> uint256:
    return len(self.items)


@external
@view
def sum() -> uint256:
    s: uint256 = 0
    for x: uint256 in self.items:
        s += x
    return s


@external
@pure
def sumOf(xs: DynArray[uint256, 20]) -> uint256:
    s: uint256 = 0
    for x: uint256 in xs:
        s += x
    return s
