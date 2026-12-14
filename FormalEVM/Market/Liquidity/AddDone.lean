import FormalEVM.Market.Liquidity.Events

namespace FormalEVM.Market.Liquidity
open World World.Execution
open EVM hiding Bytes Frame
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

private theorem depositLogs (i : Input) (e : Storage.Env) (s : Storage.State)
    (tokens minted : Nat) (xs : List Nat) (m : Bytes) (fits : 0+32 ≤ m.length)
    (room : xs.length ≤ 1) (rw : e.static = false) :
    Storage.Plain code i e ⟨1689,tokens::minted::xs,m⟩ s 3674
      ⟨1493,minted::xs,wordAtZero m minted⟩
      {s with logs := s.logs ++ [poolLog e.self addTag e.caller i.value tokens,
        unitLog e.self 0 e.caller minted]} := by
  have first : Storage.Plain code i e ⟨1689,tokens::minted::xs,m⟩ s 12
      ⟨1727,0::0::addTag::e.caller::i.value::tokens::minted::xs,m⟩ s := by
    cases xs with
    | nil => exact Paths.firstLog i e s tokens minted m
    | cons x tail =>
      have empty : tail = [] := List.eq_nil_of_length_eq_zero (by simpa using room)
      subst tail
      exact Paths.moreLog i e s tokens minted x m
  let t := {s with logs := s.logs ++ [poolLog e.self addTag e.caller i.value tokens]}
  let u := {s with logs := t.logs ++ [unitLog e.self 0 e.caller minted]}
  let b := wordAtZero m minted
  have add : Storage.Plain code i e ⟨1727,0::0::addTag::e.caller::i.value::tokens::minted::xs,m⟩
      s 1875 ⟨1728,minted::xs,m⟩ t :=
    Storage.logFour _ _ _ _ rfl (by simp; omega) rw
  have store : EVM.Path code i ⟨1728,minted::xs,m⟩ 8 ⟨1731,minted::xs,b⟩ := by
    refine .first (g:=3) (b:=⟨1729,minted::minted::xs,m⟩) rfl (by simp; omega) ?_
    refine .first (g:=2) (b:=⟨1730,0::minted::minted::xs,m⟩) rfl (by simp; omega) ?_
    exact .first (EVM.storePaid rfl fits (wordAtZero_eq m minted)) (by simp; omega) (.refl _)
  have prepare : Storage.Plain code i e ⟨1731,minted::xs,b⟩ t 12
      ⟨1769,0::32::transferTag::0::e.caller::minted::xs,b⟩ t := by
    cases xs with
    | nil => exact Paths.mintLog i e t minted b
    | cons x tail =>
      have empty : tail = [] := List.eq_nil_of_length_eq_zero (by simpa using room)
      subst tail
      exact Paths.moreMintLog i e t minted x b
  have mint := unitEvent (pc:=1769) (i:=i) (s:=t) (xs:=minted::xs) 0 e.caller minted m
    rfl (by simp; omega) rw
  have reply : Storage.Plain code i e ⟨1770,minted::xs,b⟩ u 11 ⟨1493,minted::xs,b⟩ u := by
    cases xs with
    | nil => exact Paths.initialReply i e u minted b
    | cons x tail =>
      have empty : tail = [] := List.eq_nil_of_length_eq_zero (by simpa using room)
      subst tail
      exact Paths.moreReply i e u minted x b
  have path := Storage.join first (Storage.join add (Storage.join (Storage.Path.ofPure store)
    (Storage.join prepare (Storage.join mint reply))))
  have endLogs : u = {s with logs := s.logs ++ [poolLog e.self addTag e.caller i.value tokens,
      unitLog e.self 0 e.caller minted]} := by simp [u,t,List.append_assoc]
  change Storage.Plain code i e _ _ _ _ u at path
  rw [endLogs] at path
  exact path

theorem addDone {p : Process} {tokens minted : Nat} {xs : List Nat} {m : Bytes}
    (img : image p = code) (cpu : p.cpu = ⟨1689,tokens::minted::xs,m⟩) (mem : m.length = 128)
    (room : xs.length ≤ 1) (rw : p.env.readOnly = false) (j : State) :
    eval j p = Gate.finalResult j p 3801 (addEnd p tokens minted) (.returned (write 32 minted)) := by
  let q := next p 3674 ⟨1493,minted::xs,wordAtZero m minted⟩ (added p tokens minted)
  have path : Gate.Linear p 3674 q := by
    have h := depositLogs (Pure.input p.env) (context p.journal p.env) (project p.journal p.env.owner)
      tokens minted xs m (by omega) room rw
    rw [← img,← cpu] at h
    have step := Gate.Linear.storage (p:=p) h
    have patchEq := patch_project (added p tokens minted) p.env.owner
    unfold applyStorage at step
    unfold q
    rw [← patchEq]
    exact step
  exact path.finish (done (p:=q) (v:=minted) (xs:=xs) img rfl
    (wordAtZero_fits m minted) (by omega) rw j)

end FormalEVM.Market.Liquidity
