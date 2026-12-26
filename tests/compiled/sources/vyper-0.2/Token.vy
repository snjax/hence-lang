# SPDX-License-Identifier: MIT
# @version ^0.2.16
"""
@notice A small ERC-20 with a fixed supply.
"""
event Transfer:
    sender: indexed(address)
    receiver: indexed(address)
    value: uint256

event Approval:
    owner: indexed(address)
    spender: indexed(address)
    value: uint256

name: public(String[11])
symbol: public(String[5])
decimals: public(uint256)
totalSupply: public(uint256)
balanceOf: public(HashMap[address, uint256])
allowance: public(HashMap[address, HashMap[address, uint256]])


@internal
def move(owner: address, to: address, amount: uint256):
    assert to != empty(address), "to zero"
    assert self.balanceOf[owner] >= amount, "balance"
    self.balanceOf[owner] -= amount
    self.balanceOf[to] += amount
    log Transfer(owner, to, amount)


@external
def __init__(supply: uint256):
    self.name = "Small Token"
    self.symbol = "SMALL"
    self.decimals = 18
    self.totalSupply = supply
    self.balanceOf[msg.sender] = supply
    log Transfer(empty(address), msg.sender, supply)


@external
def transfer(to: address, amount: uint256) -> bool:
    self.move(msg.sender, to, amount)
    return True


@external
def approve(spender: address, amount: uint256) -> bool:
    self.allowance[msg.sender][spender] = amount
    log Approval(msg.sender, spender, amount)
    return True


@external
def transferFrom(owner: address, to: address, amount: uint256) -> bool:
    allowed: uint256 = self.allowance[owner][msg.sender]
    assert allowed >= amount, "allowance"
    self.allowance[owner][msg.sender] = allowed - amount
    self.move(owner, to, amount)
    return True
