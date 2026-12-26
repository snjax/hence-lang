import Hence.Core.Exec.Call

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
    | skip
  all_goals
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

theorem Code.kid_some {kids : List (String × EVM.Bytes)} {m : Mem} {name : String} {at_ k : Nat}
    (h : c.kid kids m = some (name,at_,k)) : ∃ init, kids.lookup name = some init ∧ k = init.length ∧
      m.slice 0 init.length = [⟨.buf .code,at_,init.length⟩] ∧ init.length ≤ m.size ∧
      (c.bytes.extract at_ (at_+init.length)).toList = init ∧ c.clear at_ init.length = true := by
  unfold kid at h
  split at h
  · obtain ⟨⟨name',init⟩,_,h⟩ := List.exists_of_findSome?_eq_some h
    dsimp only at h
    split at h
    · next ok => cases h; exact ⟨init,ok.2.2.2.2,rfl,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1⟩
    · contradiction
  · contradiction

/-- A creation that the executor accepts, with everything it has checked. -/
structure Crafted (c : Code) (o : Outside) (s : Sym) (i n : W) where
  off : Nat
  size : Nat
  name : String
  init : EVM.Bytes
  at_ : Nat
  offset : i.num? = some off
  length : n.num? = some size
  small : size ≤ 49152
  writes : .readOnly false ∈ s.path
  known : o.kids.lookup name = some init
  starts : (s.mem.slice off size).slice 0 init.length = [⟨.buf .code,at_,init.length⟩]
  fits : init.length ≤ (s.mem.slice off size).size
  copy : (c.bytes.extract at_ (at_+init.length)).toList = init
  clear : c.clear at_ init.length = true
  flat : s.flat = true

namespace Crafted
variable {o : Outside} {v i n : W} {r : List W} (h : Crafted c o s i n)

def sent (v : W) : Sent :=
  ⟨s.vars,false,.lit 0,v,(s.mem.slice h.off h.size).drop h.init.length,s.logs,[],some h.name⟩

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
      · next name at_ k kid =>
        obtain ⟨init,known,rfl,starts,fits,copy,clear⟩ := Code.kid_some kid
        simp only [Move.make.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨⟨off,size,name,init,at_,hi,hn,Nat.le_of_not_lt small,writes,known,starts,fits,copy,clear,by simpa using flat⟩,rfl,rfl⟩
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
  have copied : EVM.slice (image p) h.at_ h.init.length = h.init := by
    refine List.ext_getElem? fun j => ?_
    rw [slice_get]
    split
    · next lt =>
      have e : (c.bytes.extract h.at_ (h.at_+h.init.length)).toList[j]? = h.init[j]? := by rw [h.copy]
      rw [Array.getElem?_toList,Array.getElem?_extract] at e
      have some_ : h.init[j]? = some h.init[j] := List.getElem?_eq_getElem lt
      rw [some_] at e ⊢
      split at e
      · rw [img.at_ ((Code.byte_clear h.clear lt).trans e)]; rfl
      · contradiction
    · next le => exact (List.getElem?_eq_none (Nat.le_of_not_lt le)).symm
  have front := congrArg (Mem.den ρ) h.starts
  rw [Mem.slice_den,slice_front (by rw [Mem.den_length]; exact h.fits)] at front
  have front : ((s.mem.slice h.off h.size).den ρ).take h.init.length = h.init := by
    rw [front]
    change EVM.slice (ρ.buf .code) h.at_ h.init.length ++ [] = _
    rw [List.append_nil,← at_.image]; exact copied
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
