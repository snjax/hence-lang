# SPDX-License-Identifier: MIT
# pragma version ~=0.4.0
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

asset: public(immutable(Asset))
totalShares: public(uint256)
sharesOf: public(HashMap[address, uint256])


@deploy
def __init__(asset_: address):
    asset = Asset(asset_)


@external
def deposit(amount: uint256) -> uint256:
    held: uint256 = staticcall asset.balanceOf(self)
    shares: uint256 = amount
    if self.totalShares != 0:
        shares = amount * self.totalShares // held
    assert shares > 0, "zero"
    self.totalShares += shares
    self.sharesOf[msg.sender] += shares
    assert extcall asset.transferFrom(msg.sender, self, amount), "in"
    log Deposit(who=msg.sender, amount=amount, shares=shares)
    return shares


@external
def redeem(shares: uint256) -> uint256:
    assert self.sharesOf[msg.sender] >= shares, "shares"
    assert shares > 0, "zero"
    amount: uint256 = shares * staticcall asset.balanceOf(self) // self.totalShares
    self.sharesOf[msg.sender] -= shares
    self.totalShares -= shares
    assert extcall asset.transfer(msg.sender, amount), "out"
    log Redeem(who=msg.sender, amount=amount, shares=shares)
    return amount
