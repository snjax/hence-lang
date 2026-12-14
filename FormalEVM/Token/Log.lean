import FormalEVM.Token.Table
import FormalEVM.Proof.Segments

namespace FormalEVM.Token
open EVM
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

def logged (s : Storage.State) (e : Storage.Env) (topic a b n : Nat) : Storage.State :=
  { s with logs := s.logs ++ [⟨e.self,[topic,a,b],write 32 n⟩] }

def logEnd (tail : Bytes) : Frame := ⟨587,[0,32],write 32 1 ++ tail⟩

private theorem noExpansion (n : Nat) (tail : Bytes) : expand (write 32 n ++ tail) 0 32 = 0 := by
  simp [expand, memCost, words]
  omega

private theorem noExtend (n : Nat) (tail : Bytes) :
    Storage.extend (write 32 n ++ tail) 0 32 = write 32 n ++ tail := by
  simp [Storage.extend]

private theorem logPrefix (i : Input) (e : Storage.Env) (s : Storage.State)
    (topic a b n : Nat) (tail : Bytes) :
    Storage.Plain code i e ⟨575,[topic,a,b],write 32 n ++ tail⟩ s 6
      ⟨579,[0,32,topic,a,b],write 32 n ++ tail⟩ s := by
  let m := write 32 n ++ tail
  refine Storage.first (g := 1) (b := ⟨576,[topic,a,b],m⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨578,[32,topic,a,b],m⟩) (t := s) rfl (by simp) ?_
  exact Storage.one rfl (by simp)

theorem logStatic (i : Input) (e : Storage.Env) (s : Storage.State)
    (topic a b n : Nat) (tail : Bytes) (stop : e.static = true)
    {entry : Storage.State} {cost need : Nat}
    (p : Storage.Path code i e {} entry cost need ⟨575,[topic,a,b],write 32 n ++ tail⟩ s)
    (gas : Nat) : Storage.run code i e gas entry = (.exception,entry) := by
  apply Storage.fail (p.trans (logPrefix i e s topic a b n tail)) _ gas
  change Storage.extra 0xa3 e ⟨579,[0,32,topic,a,b],write 32 n ++ tail⟩ s = _
  simp [Storage.extra,stop]

/-- PC 575 is shared by Approval and Transfer. Only the first word is logged,
    and the ABI bool return value overwrites that word and nothing else. -/
theorem logPath (i : Input) (e : Storage.Env) (s : Storage.State)
    (topic a b n : Nat) (tail : Bytes) (ok : e.static = false) :
    Storage.Plain code i e ⟨575,[topic,a,b],write 32 n ++ tail⟩ s 1775
      (logEnd tail) (logged s e topic a b n) := by
  let t := logged s e topic a b n
  let m := write 32 n ++ tail
  let m' := write 32 1 ++ tail
  refine Storage.join (k := 1769) (logPrefix i e s topic a b n tail) ?_
  refine Storage.first (g := 1756) (b := ⟨580,[],m⟩) (t := t) ?_ (by simp) ?_
  · change Storage.extra 0xa3 e ⟨579,[0,32,topic,a,b],m⟩ s = _
    simp only [Storage.extra,ok,m, noExpansion,noExtend]
    rfl
  refine Storage.first (g := 3) (b := ⟨582,[1],m⟩) (t := t) rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨583,[0,1],m⟩) (t := t) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨584,[],m'⟩) (t := t) ?_ (by simp) ?_
  · apply Storage.step_next
    change Action.next (3+expand m 0 32) ⟨584,[],m'⟩ = _
    rw [noExpansion]
  refine Storage.first (g := 3) (b := ⟨586,[32],m'⟩) (t := t) rfl (by simp) ?_
  exact Storage.one rfl (by simp [logEnd])

theorem logHalt (i : Input) (e : Storage.Env) (s : Storage.State) (tail : Bytes) :
    Storage.step code i e (logEnd tail) s = .halt 0 false (write 32 1) := by
  apply Storage.step_halt
  change Action.halt (expand (write 32 1 ++ tail) 0 32) false (write 32 1) = _
  rw [noExpansion]

end FormalEVM.Token
