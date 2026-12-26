# SPDX-License-Identifier: MIT
# @version ^0.2.16
"""
@notice Sells its tokens for ether. The price comes from what it holds of both.
"""
interface Token:
    def transfer(to: address, amount: uint256) -> bool: nonpayable
    def balanceOf(who: address) -> uint256: view

event Bought:
    who: indexed(address)
    paid: uint256
    tokens: uint256

token: public(address)


@external
def __init__(token_: address):
    self.token = token_


@external
@view
def price(amount: uint256) -> uint256:
    held: uint256 = Token(self.token).balanceOf(self)
    return amount * held / (self.balance + amount)


@external
@payable
def buy(least: uint256) -> uint256:
    held: uint256 = Token(self.token).balanceOf(self)
    assert msg.value > 0, "zero"
    tokens: uint256 = msg.value * held / self.balance
    assert tokens >= least, "least"
    assert Token(self.token).transfer(msg.sender, tokens), "out"
    log Bought(msg.sender, msg.value, tokens)
    return tokens
