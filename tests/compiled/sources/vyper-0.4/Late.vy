# SPDX-License-Identifier: MIT
# pragma version ~=0.4.0
"""
@notice Balances with an allowance that is looked at after the transfer, as in older versions of OpenZeppelin.
"""
balanceOf: public(HashMap[address, uint256])
allowance: public(HashMap[address, HashMap[address, uint256]])
totalSupply: public(uint256)


@deploy
def __init__():
    self.totalSupply = 10**24
    self.balanceOf[msg.sender] = 10**24


@external
def approve(spender: address, amount: uint256):
    self.allowance[msg.sender][spender] = amount


@external
def transferFrom(owner: address, to: address, amount: uint256):
    assert self.balanceOf[owner] >= amount, "balance"
    self.balanceOf[owner] -= amount
    self.balanceOf[to] += amount
    assert self.allowance[owner][msg.sender] >= amount, "allowance"
    self.allowance[owner][msg.sender] -= amount
