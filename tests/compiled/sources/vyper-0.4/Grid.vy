# SPDX-License-Identifier: MIT
# pragma version ~=0.4.0
"""
@notice A table of four rows and four columns: a mapping in a mapping, records, and an array of fixed length.
"""
struct Cell:
    amount: uint256
    by: address
    since: uint48
    count: uint48

cells: HashMap[uint256, HashMap[uint256, Cell]]
sums: public(uint256[4])


@external
def put(x: uint256, y: uint256, amount: uint256):
    assert x < 4 and y < 4, "outside"
    c: Cell = self.cells[x][y]
    self.sums[x] = self.sums[x] - c.amount + amount
    self.cells[x][y] = Cell(amount=amount, by=msg.sender, since=convert(block.timestamp, uint48), count=c.count + 1)


@external
@view
def read(x: uint256, y: uint256) -> (uint256, address, uint48, uint48):
    c: Cell = self.cells[x][y]
    return c.amount, c.by, c.since, c.count


@external
@view
def row(x: uint256) -> uint256[4]:
    values: uint256[4] = empty(uint256[4])
    for y: uint256 in range(4):
        values[y] = self.cells[x][y].amount
    return values


@external
@view
def total() -> uint256:
    s: uint256 = 0
    for x: uint256 in range(4):
        s += self.sums[x]
    return s
