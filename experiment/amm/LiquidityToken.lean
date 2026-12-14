import amm.Reads
namespace AMM
open Dispatch (flag M)
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
variable (e : Frame) (s m : Store)

namespace V1
open ABI.V1
def approvalTopic := 63486140976153616755203102783360879283472101686154884697241723088393386309925
def transferTopic := 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef
theorem copiedTopic : code.transferTopic = transferTopic := by decide +kernel

def setupState :=
  let t := put (put s 7 e.caller) 6 (e.d.load 4)
  put (put (put t 0 ((403437891440284574701105 <<< 176) % M)) 1 ((93794723518001 <<< 208) % M)) 2 18

theorem initialSetup : invoke setup e s m =
    reject (e.d.load 4 >>> 160) (reject e.d.value (reject (flag (e.d.load 4 = 0))
      (reject (s 6 ||| s 7) (write e (write e (write e (write e (write e (.ok (setupState e s) [] []))))))))) := by rfl

theorem allow : invoke approve e s m =
    reject (e.d.load 4 >>> 160) (write e (write e
      (.ok (put s (limitSlot e e.caller (e.d.load 4)) (e.d.load 36)) [1]
        [⟨[approvalTopic,e.caller,e.d.load 4],[e.d.load 36]⟩]))) := by rfl

def move (a b n : Nat) (finish : Store → Log → Result) :=
  let i := balanceSlot e a
  let j := balanceSlot e b
  let t := put s i (sub (s i) n)
  let v := add (t j) n
  let ev := Log.mk [code.transferTopic,a,b] [n]
  reject (flag (s i < n)) <| branch (sub a b)
    (write e (reject (flag (v < t j)) (write e (write e (finish (put t j v) ev)))))
    (write e (finish s ev))

theorem send : invoke transfer e s m =
    reject (e.d.load 4 >>> 160)
      (move e s e.caller (e.d.load 4) (e.d.load 36) fun t ev => .ok t [1] [ev]) := by rfl

def spend (a n : Nat) (t : Store) (ev : Log) :=
  let k := limitSlot e a e.caller
  reject (flag (t k < n)) (write e (.ok (put t k (sub (t k) n)) [1] [ev]))

theorem delegated : invoke transferFrom e s m =
    reject (e.d.load 4 >>> 160) (reject (e.d.load 36 >>> 160)
      (move e s (e.d.load 4) (e.d.load 36) (e.d.load 68) (spend e (e.d.load 4) (e.d.load 68)))) := by rfl

#print axioms initialSetup
#print axioms allow
#print axioms send
#print axioms delegated
end V1
end AMM
