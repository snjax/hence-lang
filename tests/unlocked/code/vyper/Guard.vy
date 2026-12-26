# @version ^0.3.7
interface Token:
    def transfer(to: address, amount: uint256) -> bool: nonpayable
    def transferFrom(owner: address, to: address, amount: uint256) -> bool: nonpayable

token: public(address)
total: public(uint256)
owed: public(HashMap[address, uint256])

@external
def __init__(t: address):
    self.token = t

@external
@nonreentrant("lock")
def put(amount: uint256):
    had: uint256 = self.owed[msg.sender]
    assert Token(self.token).transferFrom(msg.sender, self, amount), "in"
    self.owed[msg.sender] = had + amount
    self.total += amount

@external
@nonreentrant("lock")
def take(amount: uint256):
    had: uint256 = self.owed[msg.sender]
    assert had >= amount, "owed"
    assert Token(self.token).transfer(msg.sender, amount), "out"
    self.owed[msg.sender] = had - amount
    self.total -= amount
