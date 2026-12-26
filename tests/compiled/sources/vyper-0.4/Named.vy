# SPDX-License-Identifier: MIT
# pragma version ~=0.4.0
"""
@notice Two texts in the storage that the constructor writes, one short and one long. ERC-20 tokens keep their names like this.
"""
name: public(String[32])
motto: public(String[64])
maker: public(address)


@deploy
def __init__():
    self.name = "Wrapped Ether"
    self.motto = "One ether in, one token out, at any time"
    self.maker = msg.sender
