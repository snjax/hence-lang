import FormalEVM.LP.Meaning
import FormalEVM.IR.WordReturn

namespace FormalEVM.LP
open EVM IR

/-- Positions and checked blocks independent of the issuer and allowance
    policy. Hosts can reuse view, movement and event proofs with different
    dispatchers, storage guards and jump offsets. -/
structure Shared (c : Bytes) where
  reject : Nat
  reply : Nat
  supply : Nat
  total : Nat
  owner : Nat
  balance : Nat
  pair : Nat
  limitPC : Nat
  spender : Nat
  approveWrite : Nat
  fromPair : Nat
  receiver : Nat
  movePC : Nat
  funds : Nat
  debit : Nat
  debitWrite : Nat
  current : Nat
  creditWrite : Nat
  sent : Nat
  log : Nat
  spend : Nat
  ceiling : Nat
  deduct : Nat
  spendWrite : Nat
  approvalData : Nat
  transferData : Nat
  rejectValid : Region.reject c reject = true
  emitValid : IR.logTrue c log = true
  replyDest : (c[reply]?.getD 0).toNat = 0x5b
  replyValid : IR.wordReturn c (reply+1) = true
  approvalTopic : read 32 (c.drop approvalData) = topic "Approval"
  transferTopic : read 32 (c.drop transferData) = topic "Transfer"
  totalOp : (c[total]?.getD 0).toNat = 0x54
  balanceOp : (c[balance]?.getD 0).toNat = 0x54
  limitOp : (c[limitPC]?.getD 0).toNat = 0x54
  fundsOp : (c[funds]?.getD 0).toNat = 0x54
  currentOp : (c[current]?.getD 0).toNat = 0x54
  ceilingOp : (c[ceiling]?.getD 0).toNat = 0x54
  approveWriteOp : (c[approveWrite]?.getD 0).toNat = 0x55
  debitWriteOp : (c[debitWrite]?.getD 0).toNat = 0x55
  creditWriteOp : (c[creditWrite]?.getD 0).toNat = 0x55
  spendWriteOp : (c[spendWrite]?.getD 0).toNat = 0x55
  getTotal : ∀ (i : Input) (e : Storage.Env) (s : Storage.State),
    Storage.Plain c i e ⟨supply,[],[]⟩ s 3
      ⟨total,[1],[]⟩ s
  sendTotal : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (v : Nat),
    Storage.Plain c i e ⟨total+1,[v],[]⟩ s 11
      ⟨reply,[v],[]⟩ s
  getBalance : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (a : Nat),
    Storage.Plain c i e ⟨owner,[a],[]⟩ s 6
      ⟨balance,[((2 + a) % modulus)],[]⟩ s
  sendBalance : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (v : Nat),
    Storage.Plain c i e ⟨balance+1,[v],[]⟩ s 11
      ⟨reply,[v],[]⟩ s
  getLimit : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (a : Nat),
    Storage.Plain c i e ⟨pair,[a],[]⟩ s 82
      ⟨limitPC,[(limit a (Token.arg i 36))],write 32 a ++ write 32 (Token.arg i 36)⟩ s
  sendLimit : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (v x y : Nat),
    Storage.Plain c i e ⟨limitPC+1,[v],write 32 x ++ write 32 y⟩ s 11
      ⟨reply,[v],write 32 x ++ write 32 y⟩ s
  approved : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (n a b x y : Nat),
    Storage.Plain c i e ⟨approveWrite+1,[n,a,b],write 32 x ++ write 32 y⟩ s 19
      ⟨log,[(read 32 (c.drop approvalData)),a,b],write 32 n ++ write 32 y⟩ s
  fromArgs : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (a b : Nat),
    Storage.Plain c i e ⟨fromPair,[a,b,1],[]⟩ s 17
      ⟨movePC,[(Token.arg i 68),a,b,1],[]⟩ s
  sendArgs : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (b : Nat),
    Storage.Plain c i e ⟨receiver,[b,0],[]⟩ s 8
      ⟨movePC,[(Token.arg i 36),e.caller,b,0],[]⟩ s
  getFunds : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (n a b f : Nat),
    Storage.Plain c i e ⟨movePC,[n,a,b,f],[]⟩ s 13
      ⟨funds,[((2 + a) % modulus),((2 + a) % modulus),n,a,b,f],[]⟩ s
  enough : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (v k n a b f : Nat),
    Storage.Plain c i e ⟨funds+1,[v,k,n,a,b,f],[]⟩ s 22
      ⟨if v < n then reject else debit,[v,k,n,a,b,f],[]⟩ s
  subtract : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (v k n a b f : Nat),
    Storage.Plain c i e ⟨debit,[v,k,n,a,b,f],[]⟩ s 12
      ⟨debitWrite,[k,((v + modulus - n) % modulus),n,a,b,f],[]⟩ s
  getCurrent : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (n a b f : Nat),
    Storage.Plain c i e ⟨debitWrite+1,[n,a,b,f],[]⟩ s 12
      ⟨current,[((2 + b) % modulus),((2 + b) % modulus),n,a,b,f],[]⟩ s
  increase : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (v k n a b f : Nat),
    Storage.Plain c i e ⟨current+1,[v,k,n,a,b,f],[]⟩ s 9
      ⟨creditWrite,[k,((n + v) % modulus),n,a,b,f],[]⟩ s
  delegated : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (n a b f : Nat),
    Storage.Plain c i e ⟨creditWrite+1,[n,a,b,f],[]⟩ s 16
      ⟨if f = 0 then sent else spend,[a,b,n],[]⟩ s
  paid : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (a b n : Nat),
    Storage.Plain c i e ⟨sent,[a,b,n],[]⟩ s 18
      ⟨log,[(read 32 (c.drop transferData)),a,b],write 32 n⟩ s
  paidFrom : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (a b n x y : Nat),
    Storage.Plain c i e ⟨sent,[a,b,n],write 32 x ++ write 32 y⟩ s 15
      ⟨log,[(read 32 (c.drop transferData)),a,b],write 32 n ++ write 32 y⟩ s

/-- V1 permits replacing an allowance directly, and charges every delegated transfer. -/
structure Fragment (c : Bytes) extends Shared c where
  setLimit : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (a : Nat),
    Storage.Plain c i e ⟨spender,[a],[]⟩ s 93
      ⟨approveWrite,[(limit e.caller a),(Token.arg i 36),(Token.arg i 36),e.caller,a],write 32 e.caller ++ write 32 a⟩ s
  getCeiling : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (a b n : Nat),
    Storage.Plain c i e ⟨spend,[a,b,n],[]⟩ s 85
      ⟨ceiling,[(limit a e.caller),(limit a e.caller),a,b,n],write 32 a ++ write 32 e.caller⟩ s
  permitted : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (v k a b n x y : Nat),
    Storage.Plain c i e ⟨ceiling+1,[v,k,a,b,n],write 32 x ++ write 32 y⟩ s 22
      ⟨if v < n then reject else deduct,[v,k,a,b,n],write 32 x ++ write 32 y⟩ s
  decrease : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (v k a b n x y : Nat),
    Storage.Plain c i e ⟨deduct,[v,k,a,b,n],write 32 x ++ write 32 y⟩ s 12
      ⟨spendWrite,[k,((v + modulus - n) % modulus),a,b,n],write 32 x ++ write 32 y⟩ s
  deducted : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (a b n x y : Nat),
    Storage.Plain c i e ⟨spendWrite+1,[a,b,n],write 32 x ++ write 32 y⟩ s 11
      ⟨sent,[a,b,n],write 32 x ++ write 32 y⟩ s

end FormalEVM.LP
