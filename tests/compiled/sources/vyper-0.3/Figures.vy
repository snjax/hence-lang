# SPDX-License-Identifier: MIT
# @version ^0.3.7
"""
@notice Signed numbers, shifts, powers and the two operations modulo a number.
"""
total: public(int256)
small: public(int64)


@external
def move(by: int256):
    self.total += by


@external
def set(x: int64):
    self.small = x


@external
def grow(by: int64):
    self.small += by


@external
@pure
def half(x: int256) -> int256:
    return x / 2


@external
@pure
def rest(a: int256, b: int256) -> int256:
    return a % b


@external
@pure
def down(x: int256, n: uint256) -> int256:
    return shift(x, -convert(n, int256))


@external
@pure
def least(a: int256, b: int256) -> int256:
    return min(a, b)


@external
@pure
def cube(x: uint256) -> uint256:
    return x ** 3


@external
@pure
def tenTo(n: uint256) -> uint256:
    return 10 ** n


@external
@pure
def sumMod(a: uint256, b: uint256, m: uint256) -> uint256:
    return uint256_addmod(a, b, m)


@external
@pure
def productMod(a: uint256, b: uint256, m: uint256) -> uint256:
    return uint256_mulmod(a, b, m)
