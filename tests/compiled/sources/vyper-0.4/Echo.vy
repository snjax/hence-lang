# SPDX-License-Identifier: MIT
# pragma version ~=0.4.0
"""
@notice Texts that come in and go out. No storage, so all that happens is copying.
"""

@external
@pure
def echo(what: String[64]) -> String[64]:
    return what


@external
@pure
def pick(left: bool, a: String[64], b: String[64]) -> String[64]:
    if left:
        return a
    return b
