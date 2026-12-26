# SPDX-License-Identifier: MIT
# @version ^0.2.16
"""
@notice Shares in the tokens that the contract holds.
"""
interface Asset:
    def transfer(to: address, amount: uint256) -> bool: nonpayable
    def transferFrom(owner: address, to: address, amount: uint256) -> bool: nonpayable
    def balanceOf(who: address) -> uint256: view

event Deposit:
    who: indexed(address)
    amount: uint256
    shares: uint256

event Redeem:
    who: indexed(address)
    amount: uint256
    shares: uint256

asset: public(address)
totalShares: public(uint256)
sharesOf: public(HashMap[address, uint256])


@external
def __init__(asset_: address):
    self.asset = asset_


@external
def deposit(amount: uint256) -> uint256:
    held: uint256 = Asset(self.asset).balanceOf(self)
    shares: uint256 = amount
    if self.totalShares != 0:
        shares = amount * self.totalShares / held
    assert shares > 0, "zero"
    self.totalShares += shares
    self.sharesOf[msg.sender] += shares
    assert Asset(self.asset).transferFrom(msg.sender, self, amount), "in"
    log Deposit(msg.sender, amount, shares)
    return shares


@external
def redeem(shares: uint256) -> uint256:
    assert self.sharesOf[msg.sender] >= shares, "shares"
    assert shares > 0, "zero"
    amount: uint256 = shares * Asset(self.asset).balanceOf(self) / self.totalShares
    self.sharesOf[msg.sender] -= shares
    self.totalShares -= shares
    assert Asset(self.asset).transfer(msg.sender, amount), "out"
    log Redeem(msg.sender, amount, shares)
    return amount
