import amm.Programs
namespace AMM
open Dispatch (flag M)
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
variable (e : Frame) (s m : Store)

namespace Pool
open ABI.Pool

def onlyOwner (next : Result) := check (flag (e.caller = s 4)) next
def schedule (k : Nat) (next : Result) :=
  onlyOwner e s <| check (flag (s k = 0)) next
def due (k : Nat) (next : Result) :=
  onlyOwner e s <| check (flag (flag (e.time < s k) = 0)) <| check (s k ^^^ 0) next
def deadline := add e.time 259200
def delay (next : Result) := reject (flag (e.time > deadline e)) next

theorem cancelFee : invoke revert_new_parameters e s m =
    onlyOwner e s (write e (.ok (put s 10 0) [] [])) := by rfl

theorem cancelOwner : invoke revert_transfer_ownership e s m =
    onlyOwner e s (write e (.ok (put s 11 0) [] [])) := by rfl

theorem pause : invoke kill_me e s m =
    onlyOwner e s (check (flag (s 16 > e.time)) (write e (.ok (put s 15 1) [] []))) := by rfl

theorem unpause : invoke unkill_me e s m =
    onlyOwner e s (write e (.ok (put s 15 0) [] [])) := by rfl

def commitAdminTopic := 10902575960037813815960884686028630674050713867057865201828657739293077190965
def adminTopic := 51283180832868621894495922083656662429319960536064970377801066541888431524716
def commitFeeTopic := 24028718760248306023476155448019895353172714339455098474949862649868384935904
def feeTopic := 85972166599512385458144279549717230448103149237144275119644825197546570552785

@[simp] theorem mergeWrites (r : Result) : write e (write e r) = write e r := by
  unfold write
  cases e.static <;> rfl

theorem scheduleOwner : invoke commit_transfer_ownership e s m =
    check (flag (e.d.load 4 < m 32)) (schedule e s 11 (delay e
      (write e (write e (write e (.ok (put (put s 11 (deadline e)) 14 (e.d.load 4)) []
        [⟨[commitAdminTopic,deadline e,e.d.load 4],[]⟩])))))) := by rfl

theorem installOwner : invoke apply_transfer_ownership e s m =
    due e s 11 (write e (write e (write e (.ok (put (put s 11 0) 4 (s 14)) [] [⟨[adminTopic,s 14],[]⟩])))) := by rfl

theorem scheduleFees : invoke commit_new_fee e s m =
    schedule e s 10 (check (flag (flag (e.d.load 4 > 5000000000) = 0))
      (check (flag (flag (e.d.load 36 > 10000000000) = 0)) (delay e
        (write e (write e (write e (write e (.ok (put (put (put s 10 (deadline e)) 12 (e.d.load 4)) 13 (e.d.load 36))
          [] [⟨[commitFeeTopic,deadline e],[e.d.load 4,e.d.load 36]⟩])))))))) := by rfl

theorem installFees : invoke apply_new_fee e s m =
    due e s 10 (write e (write e (write e (write e (.ok (put (put (put s 10 0) 2 (s 12)) 3 (s 13)) []
      [⟨[feeTopic],[s 12,s 13]⟩]))))) := by rfl

#print axioms scheduleOwner
#print axioms installOwner
#print axioms scheduleFees
#print axioms installFees
end Pool
end AMM
