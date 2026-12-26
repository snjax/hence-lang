# SPDX-License-Identifier: MIT
# pragma version ~=0.4.0
"""
@notice Loops without a hint: counted ones, one inside of another, and some that halve or take away.
"""

@external
@pure
def times(a: uint256, n: uint256) -> uint256:
    assert a <= 10 ** 18 and n <= 100
    s: uint256 = 0
    for i: uint256 in range(100):
        if i >= n:
            break
        s += a
    return s


@external
@pure
def gauss(n: uint256) -> uint256:
    assert n <= 1000
    s: uint256 = 0
    for i: uint256 in range(1000):
        if i >= n:
            break
        s += i + 1
    return s


@external
@pure
def nested(a: uint256, n: uint256, m: uint256) -> uint256:
    assert a <= 10 ** 18 and n <= 50 and m <= 20
    s: uint256 = 0
    for i: uint256 in range(50):
        if i >= n:
            break
        for j: uint256 in range(20):
            if j >= m:
                break
            s += a
    return s


@external
@pure
def grow(a: uint256, n: uint256) -> uint256:
    assert a <= 10 ** 18 and n <= 60
    s: uint256 = a
    for i: uint256 in range(60):
        if i >= n:
            break
        s = s * 2
    return s


@external
@pure
def quotient(a: uint256, b: uint256) -> uint256:
    assert a <= 5000 and b > 0
    x: uint256 = a
    q: uint256 = 0
    for i: uint256 in range(5000):
        if x < b:
            break
        x -= b
        q += 1
    return q


@external
@pure
def root(y: uint256) -> uint256:
    assert y <= 2 ** 100
    low: uint256 = 0
    high: uint256 = 2 ** 51
    for i: uint256 in range(51):
        if high - low <= 1:
            break
        middle: uint256 = (low + high) // 2
        if middle * middle <= y:
            low = middle
        else:
            high = middle
    return low


@external
@pure
def bits(x: uint256) -> uint256:
    assert x > 0
    y: uint256 = x
    r: uint256 = 0
    for i: uint256 in range(256):
        if y <= 1:
            break
        y = y // 2
        r += 1
    return r


@external
@pure
def three(a: uint256, b: uint256, c: uint256) -> uint256:
    assert a <= 10 ** 18 and b <= 10 ** 18 and c <= 10 ** 18
    xs: uint256[3] = [a, b, c]
    s: uint256 = 0
    for i: uint256 in range(3):
        s += xs[i]
    return s
