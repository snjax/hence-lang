import FormalEVM.IR.Auto.ServiceLimitArgs
import FormalEVM.IR.Auto.ServicePrefixEquiv
import FormalEVM.Market.Liquidity.Layout
import FormalEVM.IR.Region
import FormalEVM.IR.Region.Steps
import FormalEVM.Proof.Arithmetic
import FormalEVM.Proof.Blocks
import FormalEVM.Proof.Fees
import FormalEVM.World.Gate
import FormalEVM.DSL.Exchange.Liquidity.Model
import FormalEVM.DSL.Exchange.Actions

/-! Check an LP settlement slice against an elaborated source, independently of
    the generator's JSON. The cut begins with the two computed prices on stack
    and ends at the next interaction or the common rejection block. -/
namespace FormalEVM.Market.Liquidity.Replay
open EVM Storage IR.Region
open DSL.LP (supply balance mint burn)
open LP (units)
open FormalEVM.Token (arg)

open IR.Auto.ServiceLimits
export IR.Auto.ServiceLimits (Bound Tests tests_iff)

section
open DSL.Exchange.Full.Liquidity.Term

private def replaceLimits (body : DSL.Service.Body)
    (a b : DSL.Expr) (gs : List Bound) : DSL.Service.Body :=
  match body with
  | .finish actions result =>
    -- The original pair of bounds follows the check of the second quote.
    let n := actions.findIdx (· == check b) + 1
    .finish (actions.take n ++ gs.map (fun g => demand (g.test a b)) ++ actions.drop (n+2)) result
  | other => other

def addEntry (gs : List Bound) (name : String := issuance.name)
    (floor : Floor := defaultFloor) : DSL.Service.Entry :=
  { issuance with name, body := match issuance.body with
    | .branch pre test yes _ => .branch pre test (replaceLimits yes deposit minted gs) (freshWith floor)
    | other => other }

def removeEntry (gs : List Bound) (name : String := redemption.name) : DSL.Service.Entry :=
  { redemption with name, body := replaceLimits redemption.body eth tokens gs }

/-- Keep the actual program for admission. Only the executable result of
    its selected method may be replaced by the normalized model. -/
def Agrees (found : Option DSL.Service.Entry) (model : DSL.Service.Entry) : Prop :=
  ∃ e, found = some e ∧ ∀ v c rs, e.execute v c rs = model.execute v c rs

private def compareEntry (found : Option DSL.Service.Entry) (model : DSL.Service.Entry) : Bool :=
  found.any (fun e => DSL.Service.PrefixEquiv.matchesEntry e model)

private theorem compared {found : Option DSL.Service.Entry} {model : DSL.Service.Entry}
    (h : compareEntry found model = true) : Agrees found model := by
  cases found with
  | none => contradiction
  | some e => exact ⟨e,rfl,DSL.Service.PrefixEquiv.execute h⟩

def Source (raw : List Nat) (adds removes : List Bound)
    (issueName : String := issuance.name) (burnName : String := redemption.name)
    (floor : Floor := defaultFloor) : Bool :=
  inScope issuance.inputs.length adds && inScope redemption.inputs.length removes &&
  match DSL.Service.parse raw DSL.Exchange.Full.imports with
  | .error _ => false
  | .ok p => decide (p.base = DSL.Exchange.program) &&
    compareEntry (p.method issueName) (addEntry adds issueName floor) &&
    compareEntry (p.method burnName) (removeEntry removes burnName)

theorem Source.bounded {raw : List Nat} {adds removes : List Bound}
    {issueName burnName : String} {floor : Floor}
    (verified : Source raw adds removes issueName burnName floor = true) :
    inScope issuance.inputs.length adds = true ∧ inScope redemption.inputs.length removes = true :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp verified).1

theorem elaborated {raw : List Nat} {adds removes : List Bound}
    {issueName burnName : String} {floor : Floor}
    (verified : Source raw adds removes issueName burnName floor = true) :
    ∃ p, DSL.Service.Translation raw DSL.Exchange.Full.imports p ∧
      p.base = DSL.Exchange.program ∧ Agrees (p.method issueName) (addEntry adds issueName floor) ∧
      Agrees (p.method burnName) (removeEntry removes burnName) := by
  replace verified := (Bool.and_eq_true_iff.mp verified).2
  split at verified
  · contradiction
  · rename_i p h
    obtain ⟨head,burn⟩ := Bool.and_eq_true_iff.mp verified
    obtain ⟨base,issue⟩ := Bool.and_eq_true_iff.mp head
    exact ⟨p,⟨by rw [h]; rfl⟩,of_decide_eq_true base,compared issue,compared burn⟩
end

def Guards (code : Bytes) (gs : List Bound) (pc next reject fee : Nat) : Prop :=
  ∀ (i : Input) (e : Env) (s : State) (x y z : Nat) (m : Bytes),
    Plain code i e ⟨pc,[x,y,z],m⟩ s fee
      ⟨if gs.all (·.holds i x y) then next else reject,[x,y,z],m⟩ s

/-- Isolate the destination before comparing conditions. In particular, a wrong
    branch should fail without reducing an entire byte array during defEq. -/
theorem destination {code : Bytes} {i : Input} {e : Env} {s : State} {a : Frame}
    {fee pc actual : Nat} {stack : List Nat} {mem : Bytes}
    (path : Plain code i e a s fee ⟨actual,stack,mem⟩ s) (same : actual = pc) :
    Plain code i e a s fee ⟨pc,stack,mem⟩ s := same ▸ path

macro "verify_limits " proof:ident : tactic =>
  `(tactic|
    (intro i e s x y z m
     refine destination ($proof i e s x y z m) ?_
     simp [List.all,Bound.holds,Token.arg,Nat.or_eq_zero_iff,Proof.flag_zero,
       gt_iff_lt,Nat.not_lt,Nat.not_le,and_comm,and_left_comm,and_assoc] <;>
       ((try split) <;> (try split) <;> first | rfl | omega)))

/-- A numerical certificate keeps the actual path and its high-water mark
    together. The untimed form reduces to the original Path proposition. -/
def Capped (cap : Option Nat) (need : Nat) (path : Prop) : Prop :=
  match cap with
  | none => path
  | some n => path ∧ need ≤ n

theorem Capped.forget {cap : Option Nat} {need : Nat} {p : Prop} (h : Capped cap need p) : p := by
  cases cap
  · exact h
  · exact h.1

/-- Compose two checked writes with arbitrary plain code between and
    around them. Meter.seq retains the SSTORE stipend requirement even
    on dirty writes. The caller supplies the sum of the plain costs. -/
theorem settleWrites {code : Bytes} {i : Input} {e : Env}
    {a b c d f g : Frame} {s t u v w z : State} {before between after : Nat}
    {k₁ v₁ k₂ v₂ : Nat} {cap : Option Nat}
    (pre : Plain code i e a s before b t)
    (first : Storage.Path code i e b t (price t e k₁ v₁) (max 2301 (price t e k₁ v₁)) c u)
    (mid : Plain code i e c u between d v)
    (second : Storage.Path code i e d v (price v e k₂ v₂) (max 2301 (price v e k₂ v₂)) f w)
    (post : Plain code i e f w after g z)
    (limit : ∀ n, cap = some n → before + 22100 + between + 22100 + after ≤ n) :
    ∃ spent need, Capped cap need (Storage.Path code i e a s spent need g z) := by
  have path := (((pre.trans first).trans mid).trans second).trans post
  cases cap with
  | none => exact ⟨_,_,path⟩
  | some n =>
    have bounds := ((((Meter.fixedWithin before).seq (Meter.putWithin t e k₁ v₁)).seq
      (Meter.fixedWithin between)).seq (Meter.putWithin v e k₂ v₂)).seq (Meter.fixedWithin after)
    exact ⟨_,_,path,Nat.le_trans bounds.2 (limit n rfl)⟩

/-- Observable exit of the local path, including exact frame, ledger and preserved
    global invariant. In a rejected branch there must be no storage writes. -/
def Settlement (code : Bytes) (i : Input) (e : Env) (start : Frame) (s : State)
    (reject : Nat) (ok : Prop) (stop : Frame) (t : State) (live : LP.Scope)
    (post : DSL.State) (cap : Option Nat := none) : Prop :=
  (ok → (∃ gas need, Capped cap need (Storage.Path code i e start s gas need stop t)) ∧
    Exchange.Represents live t post ∧ DSL.Exchange.Valid post ∧ DSL.Exchange.contract.invariant post) ∧
  (¬ok → ∃ gas stack u, Plain code i e start s gas ⟨reject,stack,start.memory⟩ u ∧ u.current = s.current)

def Addition (code : Bytes) (gs : List Bound) (pc collect issuedPc reject : Nat) (cap : Option Nat := none) : Prop :=
  ∀ (i : Input) (e : Env) (s : State) (x y : Nat) (m : Bytes) (live : LP.Scope) (state : DSL.State),
    e.static = false → e.caller < 2^160 → Exchange.Represents live s state →
    DSL.Exchange.Valid state → y < modulus →
    Settlement code i e ⟨pc,[x,y,supply state],m⟩ s reject
      (gs.all (·.holds i x y) = true ∧ supply state + y < modulus)
      ⟨collect,[x,issuedPc,x,y,supply state],m⟩
      (credit s e (supply state+y) (balance state e.caller+y)) live (mint state e.caller y) cap

def Removal (code : Bytes) (gs : List Bound) (pc refund reject : Nat) (cap : Option Nat := none) : Prop :=
  ∀ (i : Input) (e : Env) (s : State) (x y : Nat) (m : Bytes) (live : LP.Scope) (state : DSL.State),
    e.static = false → e.caller < 2^160 → Exchange.Represents live s state →
    DSL.Exchange.Valid state →
    Settlement code i e ⟨pc,[x,y,supply state],m⟩ s reject
      (gs.all (·.holds i x y) = true ∧ arg i 4 ≤ balance state e.caller)
      ⟨refund,[0,e.caller,x,0,0,0,0,x,y,supply state],m⟩
      (debit (s.touch (units e.caller)) e (supply state-arg i 4) (balance state e.caller-arg i 4))
      live (burn state e.caller (arg i 4)) cap

theorem Settlement.forget {code i e start s reject ok stop t live post cap}
    (h : Settlement code i e start s reject ok stop t live post cap) :
    Settlement code i e start s reject ok stop t live post := by
  refine ⟨fun pass => ?_, h.2⟩
  obtain ⟨⟨gas,need,path⟩,rest⟩ := h.1 pass
  exact ⟨⟨gas,need,path.forget⟩,rest⟩

theorem Addition.forget {code gs pc collect issuedPc reject cap}
    (h : Addition code gs pc collect issuedPc reject cap) : Addition code gs pc collect issuedPc reject :=
  fun i e s x y m live state rw caller rep valid fit =>
    (h i e s x y m live state rw caller rep valid fit).forget

theorem Removal.forget {code gs pc refund reject cap}
    (h : Removal code gs pc refund reject cap) : Removal code gs pc refund reject :=
  fun i e s x y m live state rw caller rep valid =>
    (h i e s x y m live state rw caller rep valid).forget

/-- No assertion about the caller before entry, the pricing subroutine, or
    the external interactions at collect and refund. -/
structure Certificate (raw : List Nat) (code : Bytes) (adds removes : List Bound)
    (addPc collect issuedPc removePc refund reject : Nat)
    (issueName : String := DSL.Exchange.Full.Liquidity.Term.issuance.name)
    (burnName : String := DSL.Exchange.Full.Liquidity.Term.redemption.name)
    (floor : DSL.Exchange.Full.Liquidity.Term.Floor := DSL.Exchange.Full.Liquidity.Term.defaultFloor) : Prop where
  parsed : Source raw adds removes issueName burnName floor = true
  deny : World.Execution.Gate.Deny code reject
  added : Addition code adds addPc collect issuedPc reject
  removed : Removal code removes removePc refund reject

theorem subExact {x y : Nat} (word : x < modulus) (le : y ≤ x) :
    (x+modulus-y)%modulus = x-y := by
  rw [show x+modulus-y = (x-y)+modulus by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem wraps {x y : Nat} (wx : x < modulus) (wy : y < modulus) (over : ¬x+y < modulus) :
    x > (x+y)%modulus := by
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

-- Storage access sites are parameters. The load/store lemmas check the opcode
-- at each site and Path.trans checks the entire stack and ledger between sites.
macro "replay_add " limits:ident fits:ident makeTotal:ident owner:ident crediting:ident
    collect:ident writeTotal:num readKey:num writeKey:num : tactic =>
  `(tactic|
    (intro i e s x y m live state rw addr rep valid wy
     have start := $limits i e s x y (supply state) m
     have check := $fits i e s x y (supply state) m
     rw [Nat.add_comm y] at check
     constructor
     · rintro ⟨ok,fit⟩
       rw [ite_eq_left ok] at start
       rw [Nat.mod_eq_of_lt fit,ite_eq_right (show ¬supply state > supply state + y by omega)] at check
       let total := supply state + y
       let key := units e.caller
       let t := issued s e total
       have read : t.current key = balance state e.caller :=
         (State.store_other s e (v:=total) (show key ≠ 1 by unfold key units; omega)).trans
           (rep.lp.funds e.caller addr)
       have bound : balance state e.caller ≤ supply state := valid.lp.issued.bound e.caller
       have lookup := $owner i e t x y (supply state) m
       rw [LP.unitKey addr] at lookup
       have get := join lookup (load (pc:=$readKey) rfl (by simp))
       have put := $crediting i e (t.touch key) (t.current key) key x y (supply state) m
       have mid := join get put
       rw [read,Nat.add_comm y,Nat.mod_eq_of_lt (by omega)] at mid
       let u := credit s e total (balance state e.caller+y)
       have pre := join (join start check) ($makeTotal i e s total x y (supply state) m)
       refine ⟨settleWrites pre (store (pc:=$writeTotal) rfl rw (by simp)) mid
         (store (pc:=$writeKey) rfl rw (by simp)) ($collect i e u x y (supply state) m) ?_,
         credit_rep rep addr y,valid.mint _ fit,(valid.mint _ fit).pre⟩
       intro n eq
       cases eq <;> (have cold := readBound (t.warm (units e.caller)); omega)
     · intro fail
       split at start
       · rename_i ok
         rw [ite_eq_left (wraps valid.lp.fits wy (fun fit => fail ⟨ok,fit⟩))] at check
         exact ⟨_,_,_,join start check,rfl⟩
       · exact ⟨_,_,_,start,rfl⟩))

macro "replay_remove " limits:ident owner:ident allowed:ident debiting:ident reduceTotal:ident
    refund:ident readKey:num writeKey:num writeTotal:num : tactic =>
  `(tactic|
    (intro i e s x y m live state rw addr rep valid
     have start := $limits i e s x y (supply state) m
     let key := units e.caller
     let loaded := s.touch key
     have lookup := $owner i e s x y (supply state) m
     rw [LP.unitKey addr] at lookup
     have get := join lookup (load (pc:=$readKey) rfl (by simp))
     have test := $allowed i e loaded (s.current key) key x y (supply state) m
     have check := join get test
     have read : s.current key = balance state e.caller := rep.lp.funds e.caller addr
     rw [read] at check
     constructor
     · rintro ⟨ok,paid⟩
       unfold arg at paid
       rw [ite_eq_left ok] at start
       rw [ite_eq_right (Nat.not_lt_of_le paid)] at check
       let funds := balance state e.caller
       let shares := supply state
       let t := loaded.store e key (funds-arg i 4)
       let u := debit loaded e (shares-arg i 4) (funds-arg i 4)
       have bound : funds ≤ shares := valid.lp.issued.bound e.caller
       have first := $debiting i e loaded funds key x y shares m
       have second := $reduceTotal i e t x y shares m
       rw [subExact (x:=funds) (Nat.lt_of_le_of_lt bound valid.lp.fits) paid] at first
       rw [subExact (x:=shares) valid.lp.fits (Nat.le_trans paid bound)] at second
       have pre := join (join start check) first
       have liveRep : Exchange.Represents live loaded state := rep.same rfl
       refine ⟨settleWrites pre (store (pc:=$writeKey) rfl rw (by simp)) second
         (store (pc:=$writeTotal) rfl rw (by simp)) ($refund i e u x y shares m) ?_,
         debit_rep liveRep addr (arg i 4),valid.burn paid,(valid.burn paid).pre⟩
       intro n eq
       cases eq <;> (have cold := readBound (s.warm (units e.caller)); omega)
     · intro fail
       split at start
       · rename_i ok
         have short : balance state e.caller < arg i 4 := Nat.lt_of_not_ge (fun h => fail ⟨ok,h⟩)
         unfold arg at short
         rw [ite_eq_left short] at check
         exact ⟨_,_,_,join start check,rfl⟩
       · exact ⟨_,_,_,start,rfl⟩))

end FormalEVM.Market.Liquidity.Replay
