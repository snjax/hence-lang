import full.Constructor

namespace Proof.Init
open AMM
open Dispatch (flag)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
variable (a : Store) (e : Frame)

def initialized (a : Store) (e : Frame) (delay : Nat) :=
  let slots := put (put (initStorage a e) 16 (add e.time delay)) 5 (a 4)
  AMM.check (flag (flag (add e.time delay < e.time) = 0))
    (.ok slots ((Artifact.initImage.drop 488).take 19641) [])

private theorem finish (delay : Nat) :
    run a e 141 ((Dispatch.fetch program.blocks 353).drop 99) [delay,e.time]
      (put (indices a 4) 192 0) (initStorage a e) [] = initialized a e delay := by
  have lp : put (indices a 4) 192 0 448 = a 4 := by rfl
  rw [clock a e 130,done,lp]
  rfl

def coinTests (a : Store) (e : Frame) :=
  AMM.check (a 1 ^^^ 0) <| AMM.check (a 2 ^^^ 0) <|
  AMM.check (a 3 ^^^ 0) (initialized a e 5184000)

private theorem verifyCoins :
    atPC a e 300 303 [a 4] (wordsAt a 5) empty = coinTests a e := by
  rw [start a e 288,coin1 a e 256,coin2 a e 224,coin3 a e 192,storeCoins a e 141,finish]
  rfl

def addressTests (a : Store) (limit : Nat) (k : Result) :=
  AMM.check (flag (a 0 < limit)) <| AMM.check (flag (a 1 < limit)) <|
  AMM.check (flag (a 2 < limit)) <| AMM.check (flag (a 3 < limit)) <|
  AMM.check (flag (a 4 < limit)) k

def written (m a : Store) :=
  put (put (put (put (put m 192 (a 0)) 192 (a 1)) 192 (a 2)) 192 (a 3)) 192 (a 4)

private theorem verifyAddresses (m : Store) :
    atPC a e (374+3) 162 [] m empty = addressTests a (m 32)
      (atPC a e 300 303 [a 4] (written m a) empty) := by
  have skip (u : Store) (v : Nat) : put u 192 v 32 = u 32 := by rfl
  rw [addr0 a e 361,addr1 a e 345,addr2 a e 329,addr3 a e 313,addr4 a e 297]
  simp only [skip]
  rfl

private theorem afterValue (m : Store) (limit : Nat)
    (mem : written m a = wordsAt a 5) (bound : m 32 = limit) :
    atPC a e (374+3) 162 [] m empty = addressTests a limit (coinTests a e) := by
  rw [verifyAddresses,mem,verifyCoins,bound]

private theorem copiedAll : written (wordsAt a 0) a = wordsAt a 5 := by rfl
private theorem limitWord : wordsAt a 0 32 = 2^160 := by
  simp [wordsAt,params,copied,List.range_succ,put]

theorem execute :
    atPC a e (374+3+23) 0 [] empty empty =
    AMM.check (flag (e.d.value = 0)) (addressTests a (2^160) (coinTests a e)) := by
  have h := afterValue a e (wordsAt a 0) (2^160) (copiedAll a) (limitWord a)
  exact (value a e 374).trans (congrArg (AMM.check (flag (e.d.value = 0))) h)

theorem installed : deploy a e = tests a e (.ok (storage a e) Artifact.image []) := by
  change atPC a e (374+3+23) 0 [] empty empty = _
  rw [execute]
  unfold coinTests initialized
  rw [Artifact.linked.2.2.2.1]
  rfl

end Proof.Init
