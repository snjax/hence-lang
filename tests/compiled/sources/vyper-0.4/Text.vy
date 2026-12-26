# SPDX-License-Identifier: MIT
# pragma version ~=0.4.0
"""
@notice One text in storage, short or long.
"""
event Said:
    who: indexed(address)
    text: String[64]

text: public(String[64])


@external
def say(what: String[64]):
    self.text = what
    log Said(who=msg.sender, text=what)


@external
@view
def size() -> uint256:
    return len(self.text)


@external
@view
def same(what: String[64]) -> bool:
    return keccak256(what) == keccak256(self.text)
