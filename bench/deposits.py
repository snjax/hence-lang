"""Measure cumulative deposits with the same guard, peer and gas checks as Collection."""
from collection import Profile, main
from backend.generate import Image


def callback(tags):
    """Probe both protected methods. Record the transfer before sending a configurable acknowledgement."""
    image = Image()
    image.emit(f"""
        SIZE 96 EQ @set JUMPI
        {tags['deposited']} 0 STORE 32 0 4 28 CALLER 70000 STATICCALL POP
        {tags['deposit']} 0 STORE 987 32 STORE 0 0 36 28 0 CALLER 70000 CALL POP
        68 LOAD DUP1 3 SSTORE 0 0 0 LOG2
        0 SLOAD 0 STORE 0 32 STORE 2 SLOAD @fail JUMPI
        1 SLOAD 0 RETURN
        fail: DEST 1 SLOAD 0 REVERT
        set: DEST 0 LOAD 0 SSTORE 32 LOAD 1 SSTORE 64 LOAD 2 SSTORE STOP
    """)
    return image.link()


DEPOSITS = Profile("Deposits", "deposit", ("deposited",), callback, cumulative=True)


if __name__ == "__main__":
    main(DEPOSITS)
