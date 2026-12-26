import Hence.Core.Exec.Echo

/-! A symbolic CREATE: which instruction it was, and what the executor has checked. -/
namespace Hence.Core.Exec
open EVM World World.Execution
set_option maxRecDepth 4000

variable {c : Code} {s t : Sym} {cost : Nat}

theorem symCall_make {o : Outside} {static : Bool} {g a v i n out m : W} {r : List W} :
    symCall o s static g a v i n out m r ≠ .make cost t := by
  intro h
  unfold symCall at h
  dsimp only at h
  repeat' first
    | contradiction
    | split at h
    | (unfold symAid at h; dsimp only at h)
    | (unfold symEcho at h; dsimp only at h)

theorem symEther_make {v : W} {k : Move} (call : k ≠ .make cost t) : symEther s v k ≠ .make cost t := fun h => by
  rcases symEther_call h with h | ⟨_,h⟩ | h
  · exact call h
  all_goals contradiction

theorem symSpecial_make {n : Nat} {st : List W} (h : symSpecial c s n st = .make cost t) :
    ∃ o v i k r, c.outside = some o ∧ n = 0xf0 ∧ st = v :: i :: k :: r ∧ symMake c o s v i k r = .make cost t := by
  unfold symSpecial at h
  split at h
  all_goals first
    | contradiction
    | (split at h
       · next o e => exact ⟨o,_,_,_,_,e,rfl,rfl,h⟩
       · contradiction)
    | (split at h
       · exact absurd h symCall_make
       · contradiction)
    | (split at h
       · exact absurd h (symEther_make symCall_make)
       · contradiction)
    | skip
  all_goals
    try unfold symRare at h
    try unfold symAnswer at h
    try unfold symCode at h
    try unfold symCopy at h
    try unfold symMove at h
    try unfold Sym.lay at h
    try unfold symPower at h
    try unfold symStore at h
    try unfold symHalt at h
    try unfold symJump at h
    try unfold Sym.pin at h
    repeat' first
      | contradiction
      | split at h

theorem symStep_make (h : symStep c s = .make cost t) :
    ∃ (o : Outside) (b : UInt8) (v i k : W) (r : List W), c.byte s.pc = some b ∧ c.outside = some o ∧
      b.toNat = 0xf0 ∧ s.stack = v :: i :: k :: r ∧ symMake c o s v i k r = .make cost t := by
  unfold symStep at h
  split at h
  · contradiction
  next b at_ =>
  dsimp only at h
  split at h
  · split at h <;> contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · split at h <;> contradiction
  split at h
  · split at h <;> contradiction
  split at h
  · split at h <;> contradiction
  split at h
  · split at h
    · unfold symLog at h
      repeat' first
        | contradiction
        | split at h
    · contradiction
  · obtain ⟨o,v,i,k,r,a,b',c',d⟩ := symSpecial_make h
    exact ⟨o,b,v,i,k,r,at_,a,b',c',d⟩

theorem Code.kid_some {kids : List (String × EVM.Bytes)} {m : Mem} {name : String} {k : Nat}
    (h : c.kid kids m = some (name,k)) : ∃ init, kids.lookup name = some init ∧ k = init.length ∧
      init.length ≤ m.size ∧ (m.slice 0 init.length).spell c = some init := by
  obtain ⟨⟨name',init⟩,_,h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  split at h
  · next ok => cases h; exact ⟨init,ok.2.2,rfl,ok.1,ok.2.1⟩
  · contradiction

/-- A creation that the executor accepts, with everything it has checked. -/
structure Crafted (c : Code) (o : Outside) (s : Sym) (i n : W) where
  off : Nat
  size : Nat
  name : String
  init : EVM.Bytes
  offset : i.num? = some off
  length : n.num? = some size
  small : size ≤ 49152
  writes : .readOnly false ∈ s.path
  known : o.kids.lookup name = some init
  fits : init.length ≤ (s.mem.slice off size).size
  flat : s.flat = true
  starts : ((s.mem.slice off size).slice 0 init.length).spell c = some init

namespace Crafted
variable {o : Outside} {v i n : W} {r : List W} (h : Crafted c o s i n)

def sent (v : W) : Sent :=
  ⟨s.vars,false,.lit 0,v,(s.mem.slice h.off h.size).drop h.init.length,s.logs,[],some h.name,none⟩

def price : Nat := 32000 + grow s h.off h.size + 2 * EVM.words h.size

def after (v : W) (r : List W) : Sym := {s.step (.var s.vars :: r) with
  mem := s.mem.extend h.off h.size
  ret := some s.vars, outer := s.vars, vars := s.vars+2, logs := [], fuel := none
  sent := h.sent v :: s.sent
  path := .test (.bin .lt (.var s.vars) (.lit (2^160))) true :: s.path}
end Crafted

theorem symMake_crafted {o : Outside} {v i n : W} {r : List W} (h : symMake c o s v i n r = .make cost t) :
    ∃ k : Crafted c o s i n, cost = k.price ∧ t = k.after v r := by
  unfold symMake at h
  split at h
  · contradiction
  split at h
  · contradiction
  next flat =>
  split at h
  · next writes =>
    split at h
    · next off size hi hn =>
      split at h
      · contradiction
      next small =>
      split at h
      · next name k kid =>
        obtain ⟨init,known,rfl,fits,starts⟩ := Code.kid_some kid
        simp only [Move.make.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨⟨off,size,name,init,hi,hn,Nat.le_of_not_lt small,writes,known,fits,by simpa using flat,starts⟩,rfl,rfl⟩
      · contradiction
    · contradiction
  · contradiction

variable [H : Hash] {ρ : Val} {p : Process} {o : Outside} {i n : W}

theorem slice_front {xs : EVM.Bytes} {n : Nat} (h : n ≤ xs.length) : EVM.slice xs 0 n = xs.take n := by
  unfold EVM.slice
  dsimp only
  rw [List.drop_zero,List.length_take,Nat.min_eq_left h,Nat.sub_self,List.replicate_zero,List.append_nil]

/-- The initcode that the machine reads is the one of the package, and what follows are the arguments. -/
theorem Crafted.initcode (h : Crafted c o s i n) (img : c.For (image p)) (at_ : At ρ s p) (v : W) :
    EVM.slice p.cpu.memory h.off h.size = h.init ++ (h.sent v).data.den ρ := by
  have front : ((s.mem.slice h.off h.size).den ρ).take h.init.length = h.init := by
    rw [← slice_front (by rw [Mem.den_length]; exact h.fits),← Mem.slice_den]
    exact Mem.spell_den (fun e => by rw [← at_.image]; exact img.at_ e) h.starts
  rw [at_.flat_mem h.flat,← Mem.slice_den]
  change _ = _ ++ ((s.mem.slice h.off h.size).drop h.init.length).den ρ
  rw [Mem.drop_den]
  conv => lhs; rw [← List.take_append_drop h.init.length ((s.mem.slice h.off h.size).den ρ),front]

/-- Some answer is always possible, for example a failure. -/
theorem make_some (act : symStep c s = .make cost t) (scope : s.within s.vars = true)
    (wf : ρ.WF) (path : s.holds ρ) (pos : 0 < s.vars) :
    ∃ σ, Agree s.vars ρ σ ∧ σ.WF ∧ t.holds σ ∧ s.vars ≤ t.vars := by
  obtain ⟨o,_,v,i,n,r,_,_,_,_,run⟩ := symStep_make act
  obtain ⟨k,_,rfl⟩ := symMake_crafted run
  have agree : Agree s.vars ρ (ρ.hears s.vars ρ.base 0 0 [] []) := Val.hears_agree pos
  refine ⟨_,agree,wf.hears pos (by decide) (by decide) (by decide) (by decide) (wf.store 0) (wf.tstore 0) (wf.rich 0),?_,Nat.le_add_right _ 2⟩
  intro f m
  rcases List.mem_cons.mp m with rfl | m
  · change Bin.eval .lt (W.den _ (.var s.vars)) (W.den _ (.lit (2^160))) ≠ 0
    rw [W.den,W.den,show (ρ.hears s.vars ρ.base 0 0 [] []).var s.vars = 0 from ite_eq_left rfl]
    decide
  · exact agree.holds scope path f m

end Hence.Core.Exec
