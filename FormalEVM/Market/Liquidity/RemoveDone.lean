import FormalEVM.Market.Liquidity.Events

namespace FormalEVM.Market.Liquidity
open World World.Execution
open EVM hiding Bytes Frame
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

private theorem removalLogs (i : Input) (e : Storage.Env) (s : Storage.State)
    (eth tokens shares : Nat) (m : Bytes) (fits : 0+32 ≤ m.length) (rw : e.static = false) :
    Storage.Plain code i e ⟨1910,[eth,tokens,shares],m⟩ s 3670
      ⟨1994,[eth,tokens,shares],wordAtZero m (read 32 (i.data.drop 4))⟩
      {s with logs := s.logs ++ [poolLog e.self removeTag e.caller eth tokens,
        unitLog e.self e.caller 0 (read 32 (i.data.drop 4))]} := by
  let n := read 32 (i.data.drop 4)
  let b := wordAtZero m n
  let t := {s with logs := s.logs ++ [poolLog e.self removeTag e.caller eth tokens]}
  have remove : Storage.Plain code i e
      ⟨1949,[0,0,removeTag,e.caller,eth,tokens,eth,tokens,shares],m⟩ s 1875
      ⟨1950,[eth,tokens,shares],m⟩ t :=
    Storage.logFour _ _ _ _ rfl (by simp) rw
  have store : EVM.Path code i ⟨1953,[n,eth,tokens,shares],m⟩ 5 ⟨1955,[eth,tokens,shares],b⟩ := by
    refine .first (g:=2) (b:=⟨1954,[0,n,eth,tokens,shares],m⟩) rfl (by simp) ?_
    exact .first (EVM.storePaid rfl fits (wordAtZero_eq m n)) (by simp) (.refl _)
  have burn := unitEvent (pc:=1993) (i:=i) (s:=t) (xs:=[eth,tokens,shares]) e.caller 0 n m
    rfl (by simp) rw
  have both := Storage.join (Paths.removeLog i e s eth tokens shares m)
    (Storage.join remove (Storage.join (Paths.removeUnits i e t eth tokens shares m)
      (Storage.join (Storage.Path.ofPure store) (Storage.join (Paths.burnLog i e t eth tokens shares b) burn))))
  simp only [t,List.append_assoc,List.cons_append,List.nil_append] at both
  exact both

private theorem replyPair {p : Process} {eth tokens shares : Nat} {m : Bytes}
    (img : image p = code) (cpu : p.cpu = ⟨1997,[eth,tokens,shares],m⟩)
    (fits : 32+32 ≤ m.length) (j : State) :
    eval j p = Gate.finalResult j p 16 p.journal (.returned (write 32 eth ++ write 32 tokens)) := by
  let b := wordAtZero m eth
  let payload := write 32 eth ++ write 32 tokens
  let dst := payload ++ m.drop (32+32)
  have stored : put b 32 (write 32 tokens) = dst := putPrefix (write_length 32 eth) fits
  have space : 32+32 ≤ b.length := by simp [b,wordAtZero]; omega
  have path : EVM.Path (image p) (Pure.input p.env) p.cpu 16 ⟨2005,[0,64,shares],dst⟩ := by
    rw [img,cpu]
    refine .first (g:=2) (b:=⟨1998,[0,eth,tokens,shares],m⟩) rfl (by simp) ?_
    refine .first (b:=⟨1999,[tokens,shares],b⟩)
      (storePaid rfl (by omega) (wordAtZero_eq m eth)) (by simp) ?_
    refine .first (g:=3) (b:=⟨2001,[32,tokens,shares],b⟩) rfl (by simp) ?_
    refine .first (b:=⟨2002,[shares],dst⟩) (storePaid rfl space stored) (by simp) ?_
    refine .first (g:=3) (b:=⟨2004,[64,shares],dst⟩) rfl (by simp) ?_
    exact .first (g:=2) rfl (by simp) (.refl _)
  refine (Gate.Linear.pure path).returned ?_ j
  change EVM.step (image p) _ ⟨2005,[0,64,shares],dst⟩ = _
  rw [img]
  change EVM.Action.halt (expand dst 0 64) false (slice dst 0 64) = _
  have size : payload.length = 64 := by simp [payload]
  have len : 0+64 ≤ dst.length := by simp [dst,size]
  have take := List.take_left (l₁ := payload) (l₂ := m.drop (32+32))
  rw [size] at take
  rw [paidMemory len,sliceTaken len,List.drop_zero]
  exact congrArg (EVM.Action.halt 0 false) take

theorem removeDone {p : Process} {eth tokens shares : Nat} {m : Bytes}
    (img : image p = code) (cpu : p.cpu = ⟨1910,[eth,tokens,shares],m⟩) (mem : m.length = 96)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = Gate.finalResult j p 3790 (removeEnd p eth tokens)
      (.returned (write 32 eth ++ write 32 tokens)) := by
  let b := wordAtZero m (read 32 (p.env.data.drop 4))
  let q := next p 3670 ⟨1994,[eth,tokens,shares],b⟩ (removed p eth tokens)
  have path : Gate.Linear p 3670 q := by
    have h := removalLogs (Pure.input p.env) (context p.journal p.env) (project p.journal p.env.owner)
      eth tokens shares m (by omega) rw
    rw [← img,← cpu] at h
    have step := Gate.Linear.storage (p:=p) h
    have patchEq := patch_project (removed p eth tokens) p.env.owner
    unfold applyStorage at step
    unfold q
    rw [← patchEq]
    exact step
  have release : Gate.Release (image q) q.cpu.pc := by
    rw [show image q = code from img]
    exact ⟨rfl,rfl,rfl⟩
  have clear : Gate.Linear q 104 (Gate.release q) :=
    release.path_rw (by change [eth,tokens,shares].length ≤ 1022; simp) rw
  exact (path.trans clear).finish (replyPair (p:=Gate.release q) (eth:=eth) (tokens:=tokens)
    (shares:=shares) (m:=b) img rfl (by simp [b,wordAtZero,mem]) j)

end FormalEVM.Market.Liquidity
