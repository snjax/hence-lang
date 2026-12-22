import Hence.IR.Bounded

namespace Hence.IR
open EVM Region
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

def wordReturn (c : Bytes) (pc : Nat) :=
  sees c pc [.op 0x5f,.op 0x52,.lit 1 32,.op 0x5f,.op 0xf3]

def logTrue (c : Bytes) (pc : Nat) :=
  sees c pc [.op 0x5b,.lit 1 32,.op 0x5f,.op 0xa3,.lit 1 1] && wordReturn c (pc+7)

variable {origin : Frame} {c : Bytes} {i : Input} {e : Storage.Env} {s t : Storage.State}
  {cap bound pc x : Nat} {m tail : Bytes}

private theorem paid (n : Nat) (rest : Bytes) : expand (write 32 n ++ rest) 0 32 = 0 := by
  simp [expand,memCost,words]
  omega

theorem replyPath {len fee : Nat} (ok : wordReturn c pc = true) (size : m.length = len)
    (cost : 3 + (memCost 32 - memCost len) = fee)
    (shape : put m 0 (write 32 x) = write 32 x ++ tail) :
    Storage.Plain c i e ⟨pc,[x],m⟩ t (2+fee+5) ⟨pc+5,[0,32],write 32 x ++ tail⟩ t ∧
    Storage.step c i e ⟨pc+5,[0,32],write 32 x ++ tail⟩ t = .halt 0 false (write 32 x) := by
  simp only [wordReturn,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨a,b,⟨d,v⟩,f,g,_⟩ := ok
  have start : Path c i ⟨pc,[x],m⟩ 2 ⟨pc+1,[0,x],m⟩ := by
    refine .cons (g := 2) ?_ (by simp) (.refl _)
    simp only [step,a]
  let r := write 32 x ++ tail
  have store : Storage.Plain c i e ⟨pc+1,[0,x],m⟩ t fee ⟨pc+2,[],r⟩ t := by
    refine Storage.one (Storage.mstore b size cost shape) ⟨?_,by simp⟩
    omega
  have last : Path c i ⟨pc+2,[],r⟩ 5 ⟨pc+5,[0,32],r⟩ := by
    refine Path.first (Proof.Steps.push1 d v) (by simp) ?_
    refine .cons (g := 2) ?_ (by simp) (.refl _)
    simp only [step,f]
  have stop : step c i ⟨pc+5,[0,32],r⟩ = .halt 0 false (write 32 x) := by
    simp only [step,g]
    change Action.halt (expand (write 32 x ++ tail) 0 32) false (write 32 x) = _
    rw [paid]
  exact ⟨Storage.join (Storage.join (Storage.Path.ofPure start) store)
    (Storage.Path.ofPure last), Storage.step_halt stop⟩

theorem ReachedFrom.reply (p : ReachedFrom origin c i e s cap ⟨pc,[x],m⟩ t)
    (ok : wordReturn c pc = true) {len fee : Nat}
    (size : m.length = len) (cost : 3 + (memCost 32 - memCost len) = fee)
    (shape : put m 0 (write 32 x) = write 32 x ++ tail) (room : cap+(2+fee+3+2) ≤ bound) :
    FinishedFrom origin c i e s bound false (write 32 x) t := by
  have q := replyPath (i := i) (e := e) (t := t) ok size cost shape
  exact (p.fixed q.1).halt q.2 (by omega)

def event (t : Storage.State) (e : Storage.Env) (tag a b n : Nat) : Storage.State :=
  { t with logs := t.logs ++ [⟨e.self,[tag,a,b],write 32 n⟩] }

theorem logTruePath {tag a b n : Nat} (ok : IR.logTrue c pc = true) (rw : e.static = false) :
    Storage.Plain c i e ⟨pc,[tag,a,b],write 32 n ++ tail⟩ t 1775
      ⟨pc+12,[0,32],write 32 1 ++ tail⟩ (event t e tag a b n) ∧
    Storage.step c i e ⟨pc+12,[0,32],write 32 1 ++ tail⟩ (event t e tag a b n) =
      .halt 0 false (write 32 1) := by
  simp only [IR.logTrue,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h,⟨d,w⟩,f,g,⟨j,z⟩,_⟩,reply⟩ := ok
  let r := write 32 n ++ tail
  have pre : Path c i ⟨pc,[tag,a,b],r⟩ 6 ⟨pc+4,[0,32,tag,a,b],r⟩ := by
    refine Path.first (g := 1) (b := ⟨pc+1,[tag,a,b],r⟩) ?_ (by simp) ?_
    · simp only [step,h]
    refine Path.first (Proof.Steps.push1 d w) (by simp) ?_
    refine .cons (g := 2) ?_ (by simp) (.refl _)
    simp only [step,f]
  have emitLog : Storage.Plain c i e ⟨pc+4,[0,32,tag,a,b],r⟩ t 1756
      ⟨pc+5,[],r⟩ (event t e tag a b n) := by
    refine Storage.one ?_ (by simp)
    simp only [Storage.step,step,g]
    change Storage.extra 0xa3 e ⟨pc+4,[0,32,tag,a,b],r⟩ t = _
    have noExtend : Storage.extend r 0 32 = r := by simp [Storage.extend,r]
    simp only [Storage.extra,rw,noExtend,r,paid]
    rfl
  have yes : Path c i ⟨pc+5,[],r⟩ 3 ⟨pc+7,[1],r⟩ :=
    .cons (Proof.Steps.push1 j z) (by simp) (.refl _)
  have q := Storage.join (Storage.join (Storage.Path.ofPure (e := e) (s := t) pre) emitLog)
    (Storage.Path.ofPure yes)
  have zero : memCost 32 - memCost r.length = 0 := by
    simpa only [expand,Nat.reduceEqDiff,↓reduceIte,Nat.zero_add,r] using paid n tail
  have last := replyPath (i := i) (e := e) (t := event t e tag a b n) (m := r) (x := 1)
    (tail := tail) (fee := 3) reply rfl (by rw [zero]) rfl
  exact ⟨Storage.join q last.1,last.2⟩

theorem ReachedFrom.logTrue {tag a b n : Nat}
    (p : ReachedFrom origin c i e s cap ⟨pc,[tag,a,b],write 32 n ++ tail⟩ t)
    (ok : IR.logTrue c pc = true) (rw : e.static = false) (room : cap+1775 ≤ bound) :
    FinishedFrom origin c i e s bound false (write 32 1) (event t e tag a b n) := by
  have q := logTruePath (i := i) (t := t) (tail := tail) (tag := tag) (a := a) (b := b)
    (n := n) ok rw
  exact (p.fixed q.1).halt q.2 room

end Hence.IR
