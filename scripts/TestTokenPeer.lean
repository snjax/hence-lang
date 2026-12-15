import FormalEVM.IR.Auto.Batch.TokenPeer

open FormalEVM DSL.Fixed IR.Auto.Batch.TokenPeer

namespace TestTokenPeer
def sendTo : Header := ⟨"transfer", [.scalar .address, .scalar .uint], [.scalar .bool], false⟩
def balance : Header := ⟨"balanceOf", [.scalar .address], [.scalar .uint], true⟩

#guard supports [sendTo, balance]
#guard !supports [{sendTo with view := true}]
#guard !supports [{sendTo with outputs := []}]
#guard !supports [{sendTo with outputs := [.scalar .uint]}]
#guard !supports [{sendTo with inputs := [.scalar .uint, .scalar .address]}]
#guard !supports [{balance with view := false}]
#guard !supports [balance, {balance with outputs := [.scalar .address]}]
end TestTokenPeer
