import Hence.Core.Exec.Sound
import Hence.Core.Exec.Abi
import Hence.World.ExecutionCall

/-! A symbolic call describes the real one, whatever the other contract answers.

The answer is described by a valuation: a flag, the returned bytes and the
world. The certificate has to hold for all of them. -/
namespace Hence.Core.Exec
open EVM World World.Execution
open World.Calls hiding data

set_option maxRecDepth 4000

variable {c : Code} {s t : Sym} {cost : Nat}

/-! ### Which instruction it was -/

/-- The operands of a CALL or STATICCALL. -/
structure Operands where
  outside : Outside
  static : Bool
  gas : W
  target : W
  value : W
  off : W
  size : W
  out : W
  room : W
  rest : List W

namespace Operands
def opcode (o : Operands) : Nat := if o.static then 0xfa else 0xf1
def stack (o : Operands) : List W :=
  if o.static then o.gas :: o.target :: o.off :: o.size :: o.out :: o.room :: o.rest
  else o.gas :: o.target :: o.value :: o.off :: o.size :: o.out :: o.room :: o.rest
def run (o : Operands) (s : Sym) : Move :=
  symCall o.outside s o.static o.gas o.target o.value o.off o.size o.out o.room o.rest
end Operands

theorem symEther_call {k m : Move} {v : W} (h : symEther s v k = m) : k = m ∨ (∃ q, m = .ask q) ∨ m = .stop 0 .fault (.parts []) := by
  unfold symEther at h
  repeat' first
    | exact .inl h
    | exact .inr (.inl ⟨_,h.symm⟩)
    | exact .inr (.inr h.symm)
    | split at h

/-- A call instruction, to another contract, to a library or to the machine itself. -/
def Move.dials : Move → Prop
  | .call .. | .aid .. | .copy .. => True
  | _ => False

theorem symMake_dials {o : Outside} {v i n : W} {r : List W} : ¬ (symMake c o s v i n r).dials := by
  unfold symMake
  repeat' first
    | exact id
    | split

theorem symSpecial_dials {m : Move} (remote : m.dials) {n : Nat} {st : List W} (h : symSpecial c s n st = m) :
    ∃ o : Operands, c.outside = some o.outside ∧ n = o.opcode ∧ st = o.stack ∧ o.run s = m := by
  unfold symSpecial at h
  split at h
  all_goals first
    | (subst h; exact remote.elim)
    | (split at h
       · exact absurd (h ▸ remote) symMake_dials
       · subst h; exact remote.elim)
    | (split at h
       · next o e =>
         rcases symEther_call h with h | ⟨_,h⟩ | h
         · exact ⟨⟨o,false,_,_,_,_,_,_,_,_⟩,e,rfl,rfl,h⟩
         all_goals subst h; exact remote.elim
       · subst h; exact remote.elim)
    | (split at h
       · next o e => exact ⟨⟨o,true,_,_,.lit 0,_,_,_,_,_⟩,e,rfl,rfl,h⟩
       · subst h; exact remote.elim)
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
      | (subst h; exact remote.elim)
      | split at h

theorem symStep_dials {m : Move} (remote : m.dials) (h : symStep c s = m) :
    ∃ (o : Operands) (b : UInt8), c.byte s.pc = some b ∧ c.outside = some o.outside ∧
      b.toNat = o.opcode ∧ s.stack = o.stack ∧ o.run s = m := by
  unfold symStep at h
  split at h
  · subst h; exact remote.elim
  next b at_ =>
  dsimp only at h
  split at h
  · split at h <;> (subst h; exact remote.elim)
  split at h
  · subst h; exact remote.elim
  split at h
  · subst h; exact remote.elim
  split at h
  · split at h <;> (subst h; exact remote.elim)
  split at h
  · split at h <;> (subst h; exact remote.elim)
  split at h
  · split at h <;> (subst h; exact remote.elim)
  split at h
  · split at h
    · unfold symLog at h
      repeat' first
        | (subst h; exact remote.elim)
        | split at h
    · subst h; exact remote.elim
  · obtain ⟨o,a,b',c',d⟩ := symSpecial_dials remote h
    exact ⟨o,b,at_,a,b',c',d⟩

theorem symStep_call (h : symStep c s = .call cost t) :
    ∃ (o : Operands) (b : UInt8), c.byte s.pc = some b ∧ c.outside = some o.outside ∧
      b.toNat = o.opcode ∧ s.stack = o.stack ∧ o.run s = .call cost t := symStep_dials (m := .call cost t) trivial h

/-- A call that the executor accepts, with everything it has checked. -/
structure Placed (o : Operands) (s : Sym) (cost : Nat) (t : Sym) where
  n : Nat
  words : Nat
  /-- What is sent, the memory after the answer, and what this adds to its price. -/
  data : Mem
  space : Space
  toll : Nat
  size : o.size.count s.path = some n
  room : o.room.count s.path = some (32*words)
  span : s.span o.off n o.out (heard s.vars words) = some (data,space,toll)
  few : words ≤ longest
  /-- `none` if the CALL passes on all gas, else the constant that it names. -/
  named : Option Nat
  gas_ : o.outside.named s o.static o.gas o.size = some named
  closed : o.outside.shut s = true ∨ o.static = true ∧ s.still = true ∨ o.outside.open_ o.static s ≠ []
  pays : o.static = true ∨ o.value.num? = some 0 ∨ .readOnly false ∈ s.path ∨ o.value.vanishes s.path = true

namespace Placed
variable {o : Operands} (h : Placed o s cost t)

def sent : Sent := ⟨s.vars,o.static,o.target,if o.static then .lit 0 else o.value,
  h.data,s.logs,o.outside.open_ o.static s,none,h.named⟩

/-- A CALL that passes on all gas names the variable of GAS. -/
theorem fuel (all : h.named = none) : ∃ x, s.fuel = some x ∧ o.gas = .var x := by
  have e := h.gas_
  rw [all] at e
  unfold Outside.named at e
  split at e
  · next f =>
    cases w : s.fuel with
    | none => rw [w] at f; cases f
    | some x => rw [w] at f; exact ⟨x,rfl,(Option.some.inj f).symm⟩
  · dsimp only at e
    split at e <;> simp at e

/-- A CALL that names less than all gas pays without calldata while all methods are closed, and names at most an amount of
the specification. -/
theorem capped {c : Nat} (some_ : h.named = some c) : (o.gas.range s.path 8).2 = c ∧ o.size.num? = some 0 ∧ o.static = false ∧
    o.outside.open_ o.static s = [] ∧ ∃ g ∈ o.outside.caps, c ≤ g := by
  have e := h.gas_
  rw [some_] at e
  unfold Outside.named at e
  split at e
  · simp at e
  · dsimp only at e
    split at e
    · next ok =>
      have same : (o.gas.range s.path 8).2 = c := by simpa using e
      obtain ⟨size,static,quiet,caps⟩ := ok
      simp only [List.isEmpty_iff,List.any_eq_true,decide_eq_true_eq] at quiet caps
      rw [same] at caps
      exact ⟨same,size,static,quiet,caps⟩
    · simp at e

/-- What the machine of Cancun can charge. -/
def least : Nat := h.toll + 2600 +
  if o.static || o.value.num? = some 0 then 0 else 34000

/-- What is counted. Since Prague an account can delegate to the code of another one (EIP-7702), and to read that one costs up to
2600 more. A call with ether has this already: its price holds 25000 for a new account, and an account that delegates is not new. -/
def price : Nat := h.least + if o.static || o.value.num? = some 0 then 2600 else 0

theorem least_le : h.least ≤ h.price := Nat.le_add_right _ _

def after : Sym := {(s.step (.var s.vars :: o.rest)).laid h.space with
  ret := some s.vars, outer := s.vars, vars := s.vars+2, logs := [], fuel := none
  epoch := if (o.outside.open_ o.static s).isEmpty then s.epoch else s.vars
  writes := if (o.outside.open_ o.static s).isEmpty then s.writes else []
  sent := h.sent :: s.sent
  path := .test (.bin .lt (.var s.vars) (.lit 2)) true :: (s.manning o.target s.vars ++ s.path)}
end Placed

theorem Operands.placed {o : Operands} (h : o.run s = .call cost t) :
    ∃ p : Placed o s cost t, cost = p.price ∧ t = p.after ∧ o.outside.help s.pc = none := by
  unfold Operands.run symCall at h
  split at h
  · unfold symAid at h
    dsimp only at h
    repeat' first
      | contradiction
      | split at h
  next here =>
  split at h
  · unfold symEcho at h
    dsimp only at h
    repeat' first
      | contradiction
      | split at h
  split at h
  · contradiction
  next named gas =>
  split at h
  · contradiction
  next closed =>
  split at h
  · contradiction
  next pays =>
  split at h
  · next n m hn hm =>
    split at h
    · contradiction
    next whole =>
    split at h
    · contradiction
    split at h
    · contradiction
    next few =>
    split at h
    · contradiction
    next data t g e =>
    obtain ⟨k,rfl⟩ : ∃ k, m = 32*k := ⟨m/32,by omega⟩
    rw [Nat.mul_div_cancel_left k (by decide)] at e few
    simp only [Move.call.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨⟨n,k,data,t,g,hn,hm,e,Nat.le_of_not_lt few,named,gas,?_,?_⟩,rfl,rfl,Option.eq_none_iff_forall_ne_some.mpr fun a e => here a e⟩
    · cases x : o.outside.shut s
      · refine .inr ?_
        rw [x] at closed
        cases y : (o.static && s.still) with
        | true => exact .inl (by simpa using y)
        | false =>
          rw [y] at closed
          exact .inr (by simpa using closed)
      · exact .inl rfl
    · simp only [Bool.not_eq_true,Bool.not_eq_false',Bool.or_eq_true,decide_eq_true_eq,or_assoc] at pays
      exact pays
  · contradiction

/-! ### A call of a library -/

/-- The state after the call of a library. Nothing outside of the frame has changed. -/
def Placed.quiet {o : Operands} (h : Placed o s cost t) (a : Help) (args : List W) : Sym :=
  {(s.step (.var s.vars :: o.rest)).laid h.space with
    ret := some s.vars, vars := s.vars+2, fuel := none, aids := s.vars :: s.aids
    path := .law a.fact (a.words s.vars args) :: .test (.bin .lt (.var s.vars) (.lit 2)) true :: s.path}

/-- What the executor has checked before it goes on after a library. -/
structure Helped (o : Operands) (s : Sym) (cost guard : Nat) (law : Law) (args : List W) (t : Sym) where
  aid : Help
  call : Placed o s cost t
  here : o.outside.help s.pc = some aid
  static : o.static = true
  some_ : aid.outputs ≠ 0
  target : o.target.num? = some aid.address
  closed : o.outside.shut s = true ∨ s.still = true
  size : call.n = 4+32*aid.inputs
  short : call.n < 2^64
  room : call.words = aid.outputs
  found : aid.args call.data = some args
  law : law = aid.law
  -- a library is no account that delegates, its code is known
  price : cost = call.least + aid.gas
  guard : guard = call.least + aid.gas + aid.gas/63 + 1
  after : t = call.quiet aid args
  /-- A library gets all gas. -/
  all : call.named = none

theorem Operands.helped {o : Operands} {guard : Nat} {law : Law} {args : List W}
    (h : o.run s = .aid cost guard law args t) : Nonempty (Helped o s cost guard law args t) := by
  unfold Operands.run symCall at h
  split at h
  case h_2 =>
    repeat' first
      | contradiction
      | split at h
      | (unfold symEcho at h; dsimp only at h)
  next a here =>
  unfold symAid at h
  split at h
  · contradiction
  next fuel =>
  split at h
  · contradiction
  next static =>
  split at h
  · contradiction
  next some_ =>
  split at h
  · contradiction
  next target =>
  split at h
  · contradiction
  next closed =>
  split at h
  · next n m hn hm =>
    split at h
    · contradiction
    next long =>
    have ⟨len,room,short,few⟩ : n = 4+32*a.inputs ∧ m = 32*a.outputs ∧ n < 2^64 ∧ a.outputs ≤ longest := by omega
    subst len room
    split at h
    · contradiction
    split at h
    · contradiction
    next data t g e =>
    split at h
    · contradiction
    next args_ found =>
    simp only [Move.aid.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    have static : o.static = true := by simpa using static
    have closed : o.outside.shut s = true ∨ s.still = true := by
      cases x : o.outside.shut s with
      | true => exact .inl rfl
      | false => rw [x] at closed; exact .inr (by simpa using closed)
    have own {k : Nat} : k + 2600 + (if o.static || o.value.num? = some 0 then 0 else 34000) = k + 2600 := by
      rw [static]; rfl
    refine ⟨a,⟨_,a.outputs,data,t,g,hn,hm,e,few,none,?_,closed.imp id fun x => .inl ⟨static,x⟩,.inl static⟩,here,static,some_,
      Decidable.not_not.mp target,closed,rfl,short,rfl,found,rfl,?_,?_,rfl,rfl⟩
    · unfold Outside.named; rw [if_pos (Decidable.not_not.mp fuel)]
    · unfold Placed.least; rw [own]
    · unfold Placed.least; rw [own]
  · contradiction

theorem symStep_aid {guard : Nat} {law : Law} {args : List W} (h : symStep c s = .aid cost guard law args t) :
    ∃ (o : Operands) (b : UInt8), c.byte s.pc = some b ∧ c.outside = some o.outside ∧
      b.toNat = o.opcode ∧ s.stack = o.stack ∧ Nonempty (Helped o s cost guard law args t) :=
  have ⟨o,b,at_,out,op,stack,ran⟩ := symStep_dials (m := .aid cost guard law args t) trivial h
  ⟨o,b,at_,out,op,stack,Operands.helped ran⟩

/-! ### The machine -/

variable [H : Hash] {p : Process}

omit H in
theorem num_lt {w : W} {n : Nat} (h : w.num? = some n) : n < modulus := by
  unfold W.num? at h
  split at h <;> cases h
  exact Nat.mod_lt _ (by decide)

theorem heard_size (id words : Nat) : (heard id words).size = 32*words := by
  unfold heard Mem.size
  rw [List.map_map]
  induction words with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih]; rfl

section Reached
omit H

/-- How long the memory is while a call runs. -/
def reached (b : EVM.Bytes) (i n out m : Nat) : Nat := 32 * EVM.words (max b.length (max (endOf i n) (endOf out m)))

theorem reached_le (b : EVM.Bytes) (i n out m : Nat) :
    b.length ≤ reached b i n out m ∧ endOf i n ≤ reached b i n out m ∧ endOf out m ≤ reached b i n out m := by
  unfold reached EVM.words; omega

theorem slice_grown {b : EVM.Bytes} {k : Nat} (le : b.length ≤ k) (i n : Nat) : slice (slice b 0 k) i n = slice b i n := by
  refine slice_ext (slice_length ..) (slice_length ..) fun j lt => ?_
  simp only [slice_get,ite_eq_left lt,Option.getD_some]
  split
  · rw [Nat.zero_add]; rfl
  · rw [List.getElem?_eq_none (by omega)]

theorem grown_extend {b : EVM.Bytes} {k i n : Nat} (le : b.length ≤ k) (fit : endOf i n ≤ k) :
    ∃ c, slice b 0 k = EVM.Storage.extend b i n ++ c := by
  rw [slice_pad,List.drop_zero,List.take_of_length_le le]
  unfold EVM.Storage.extend endOf at *
  split
  · exact ⟨_,rfl⟩
  · next no =>
    rw [ite_eq_right (by omega)] at fit
    refine ⟨List.replicate (k-(i+n)) 0,?_⟩
    rw [List.append_assoc,List.replicate_append_replicate]
    congr 2; omega

end Reached

/-- The memory of a call, as the executor describes it. -/
theorem Sym.span_den {ρ : Val} (wf : ρ.WF) (path : s.holds ρ) {b : EVM.Bytes} (h : s.space.Is ρ b) {i out : W} {n g : Nat} {d x : Mem}
    {u : Space} (e : s.span i n out d = some (x,u,g)) :
    let k := reached b (i.den ρ) n (out.den ρ) d.size
    x.den ρ = slice (slice b 0 k) (i.den ρ) n ∧ u.Is ρ (put (slice b 0 k) (out.den ρ) (d.den ρ)) ∧ memCost k - memCost b.length ≤ g := by
  dsimp only
  have ⟨long,read_,write_⟩ := reached_le b (i.den ρ) n (out.den ρ) d.size
  generalize e' : reached b (i.den ρ) n (out.den ρ) d.size = k at *
  unfold Sym.span at e
  split at e
  · next a o flat hi ho =>
    cases e
    have ⟨none_,firm⟩ := Sym.flat_eq flat
    have same : b = s.mem.den ρ := by
      change Lay ρ s.mem s.high s.loose b at h
      rw [none_,firm] at h; exact h.flat
    have len : s.mem.size = b.length := by rw [same,Mem.den_length]
    have k_ : 32 * EVM.words (max s.mem.size (max (endOf a n) (endOf o d.size))) = k := by
      rw [← e',len,num_den hi,num_den ho]; rfl
    rw [k_,len]
    refine ⟨?_,Lay.of ?_,Nat.le_refl _⟩
    · rw [Mem.slice_den,Mem.slice_den,num_den hi,same]
    · rw [Mem.put_den,Mem.slice_den,num_den ho,same]
  · split at e <;> try contradiction
    next sent t g₁ seen =>
    simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨⟨u',g₂⟩,filled,rfl,rfl,rfl⟩ := e
    have ⟨den,is_,cost₁⟩ := Sym.view_den wf path h seen
    have loosen (c : EVM.Bytes) : (s.laid {t with loose := true}).space.Is ρ (EVM.Storage.extend b (i.den ρ) n ++ c) :=
      ⟨is_.rooms.append c,Nat.le_trans is_.size (by rw [List.length_append]; omega),nofun⟩
    obtain ⟨c,whole⟩ := grown_extend long read_
    have path' : (s.laid {t with loose := true}).holds ρ := path
    refine ⟨by rw [den,slice_grown long],?_,?_⟩
    · rw [whole]; exact (Sym.fill_den wf path' (loosen c) filled).1
    · have cost₂ := (Sym.fill_den wf path' (loosen []) filled).2
      rw [List.append_nil] at cost₂
      have top : memCost k = memCost (max b.length (max (endOf (i.den ρ) n) (endOf (out.den ρ) d.size))) := by
        have (a : Nat) : EVM.words (32*EVM.words a) = EVM.words a := by unfold EVM.words; omega
        rw [← e']; unfold reached memCost; rw [this]
      have len : (EVM.Storage.extend b (i.den ρ) n).length = max b.length (endOf (i.den ρ) n) := by
        unfold EVM.Storage.extend endOf
        split
        · split <;> omega
        · rw [List.length_append,List.length_replicate,ite_eq_right (by omega)]; omega
      unfold EVM.expand at cost₁ cost₂
      rw [len] at cost₂
      rw [top]
      have a : memCost (max b.length (endOf (i.den ρ) n)) ≤ memCost b.length + g₁ := by
        unfold endOf
        split at cost₁
        · next z => rw [ite_eq_left z,Nat.max_zero]; omega
        · next z =>
          rw [ite_eq_right z]
          rcases Nat.le_total b.length (i.den ρ + n) with le | le
          · rw [Nat.max_eq_right le]; omega
          · rw [Nat.max_eq_left le]; omega
      have b_ : memCost (max b.length (max (endOf (i.den ρ) n) (endOf (out.den ρ) d.size))) ≤
          memCost (max b.length (endOf (i.den ρ) n)) + g₂ := by
        rw [← Nat.max_assoc]
        generalize max b.length (endOf (i.den ρ) n) = y at *
        unfold endOf
        split at cost₂
        · next z => rw [ite_eq_left z,Nat.max_zero]; omega
        · next z =>
          rw [ite_eq_right z]
          rcases Nat.le_total y (out.den ρ + d.size) with le | le
          · rw [Nat.max_eq_right le]; omega
          · rw [Nat.max_eq_left le]; omega
      omega

/-- The call that a message starts, with the gas that the machine passes on (`forwarded`). -/
def ticket (p : Process) (m : Message) : Call :=
  let budget := p.env.gas - overhead p m
  let reserve := forwarded budget m.requested
  let memory := EVM.slice p.cpu.memory 0 (m.memorySize p.cpu.memory)
  ⟨{p with
      cpu := ⟨p.cpu.pc+1,m.rest,memory⟩
      env := {p.env with gas := budget - reserve}
      journal := p.journal.touch m.target
      returnData := []},m,
    ⟨m.target,m.target,p.env.owner,m.transfer,EVM.slice memory m.inOffset m.inSize,
      reserve + stipend m,match m.kind with | .staticCall => true | _ => p.env.readOnly⟩⟩

/-- A message that names at least the gas of the frame passes on all but the 64th part. -/
theorem forwarded_all {budget requested : Nat} (rich : budget ≤ requested) :
    forwarded budget requested = budget - budget/64 := by
  unfold forwarded; omega

theorem forwarded_le (budget requested : Nat) : forwarded budget requested ≤ budget := by
  unfold forwarded; omega

omit H in
theorem invoke_eq {m : Message} (kind : m.kind ≠ .delegateCall)
    (pays : m.transfer = 0 ∨ p.env.readOnly = false) : invoke p m =
      if p.env.gas < overhead p m then .exception else
      if p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < m.transfer then
        .refused (finishCall (ticket p m) ⟨(ticket p m).suspended.journal,.refused,(ticket p m).child.gas,[]⟩)
      else .entered (ticket p m) := by
  unfold invoke
  dsimp only
  split
  · rfl
  obtain ⟨kd,target,requested,i,n,out,room,rest⟩ := m
  cases kd with
  | delegateCall => exact absurd rfl kind
  | staticCall => rfl
  | call v =>
    have no : (p.env.readOnly && v != 0) = false := by
      rcases pays with z | ro
      · rw [show v = 0 from z]; simp
      · rw [ro]; rfl
    simp only [Frame.child,no]
    rfl

namespace Placed
variable {o : Operands} {ρ : Val} (h : Placed o s cost t)

def message (ρ : Val) : Message := ⟨if o.static then .staticCall else .call (o.value.den ρ),
  o.target.address ρ,o.gas.den ρ,o.off.den ρ,h.n,o.out.den ρ,32*h.words,o.rest.map (W.den ρ)⟩

theorem parsed (wf : ρ.WF) (path : s.holds ρ) {b : UInt8} (op : b.toNat = o.opcode) :
    parse b (o.stack.map (W.den ρ)) = .call (h.message ρ) := by
  have c := W.count_den wf path h.size
  have e := W.count_den wf path h.room
  unfold parse message
  unfold Operands.opcode at op
  unfold Operands.stack
  rw [op]
  cases x : o.static <;> simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,c,e] <;> rfl

/-- What the call makes of the memory, whatever comes back. -/
theorem spans (at_ : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) :
    let k := (h.message ρ).memorySize p.cpu.memory
    h.data.den ρ = slice (slice p.cpu.memory 0 k) (o.off.den ρ) h.n ∧
      h.space.Is ρ (put (slice p.cpu.memory 0 k) (o.out.den ρ) ((heard s.vars h.words).den ρ)) ∧
      memCost k - memCost p.cpu.memory.length ≤ h.toll := by
  have := Sym.span_den wf path at_.mem h.span
  rwa [heard_size] at this

theorem data_length (at_ : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) : (h.data.den ρ).length = h.n := by
  rw [(h.spans at_ wf path).1,slice_length]

theorem transfer_eq : (h.message ρ).transfer = if o.static then 0 else o.value.den ρ := by
  unfold message Message.transfer
  cases o.static <;> rfl

theorem overhead_le (at_ : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) : overhead p (h.message ρ) ≤ h.least := by
  have toll := (h.spans at_ wf path).2.2
  unfold overhead least
  rw [h.transfer_eq]
  dsimp only at toll ⊢
  have free : (o.static || decide (o.value.num? = some 0)) = true →
      (if o.static = true then 0 else o.value.den ρ) = 0 := by
    intro e
    rw [Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with e | e
    · rw [ite_eq_left e]
    · rw [num_den (ρ := ρ) e]; split <;> rfl
  by_cases e : (o.static || decide (o.value.num? = some 0)) = true
  · rw [ite_eq_left (free e),ite_eq_left e]
    split <;> omega
  · rw [ite_eq_right e]
    have cap : (if p.journal.ledger.alive (h.message ρ).target = true then 0 else 25000) ≤ 25000 := by
      split <;> decide
    have paid : (if (if o.static = true then 0 else o.value.den ρ) = 0 then 0 else
        9000 + if p.journal.ledger.alive (h.message ρ).target = true then 0 else 25000) ≤ 34000 := by
      by_cases z : (if o.static = true then 0 else o.value.den ρ) = 0
      · rw [ite_eq_left z]; exact Nat.zero_le _
      · rw [ite_eq_right z]; omega
    split <;> omega

/-- How the call starts. -/
theorem dials (at_ : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) {b : UInt8} (op : b.toNat = o.opcode)
    (here : (image p)[p.cpu.pc]? = some b) (st : s.stack = o.stack) :
    let m := h.message ρ
    beginCall p = if p.env.gas < overhead p m then .exception else
      if p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < m.transfer then
        .refused (finishCall (ticket p m) ⟨(ticket p m).suspended.journal,.refused,(ticket p m).child.gas,[]⟩)
      else match (ticket p m).builtin with
        | some a => .answered (ticket p m) a
        | none => .entered (ticket p m) := by
  have begin_ := begin_parsed (p := p) (m := h.message ρ) (by
    change parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack = _
    rw [here,at_.stack,st,Option.getD_some,h.parsed wf path op])
  have pays : (h.message ρ).transfer = 0 ∨ p.env.readOnly = false := by
    rw [h.transfer_eq]
    rcases h.pays with e | e | e | e
    · exact .inl (ite_eq_left e)
    · left; rw [num_den (ρ := ρ) e]; split <;> rfl
    · exact .inr (readOnly_of at_ path e)
    · left; rw [W.vanishes_den wf path e]; split <;> rfl
  dsimp only
  rw [begin_,invoke_eq (by unfold message; cases o.static <;> nofun) pays]
  by_cases low : p.env.gas < overhead p (h.message ρ)
  · simp only [low,↓reduceIte]
  by_cases no : p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < (h.message ρ).transfer
  · simp only [low,no,↓reduceIte]
  · simp only [low,no,↓reduceIte]
    cases (ticket p (h.message ρ)).builtin <;> rfl

theorem steps {b : UInt8} (op : b.toNat = o.opcode) (here : (image p)[p.cpu.pc]? = some b) :
    step p = match beginCall p with
    | .exception => .halt .exception 0
    | .refused q => .next q
    | .answered t a => .next (finishCall t a)
    | .entered t => .enter t
    | .unsupported => .unsupported := by
  have op' : opcode p = o.opcode := by unfold opcode; rw [here]; exact op
  exact step_dial (by rw [op']; unfold Operands.opcode; cases o.static <;> simp)

/-- What the frame asks for. -/
theorem asks (at_ : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) {b : UInt8} (op : b.toNat = o.opcode)
    (here : (image p)[p.cpu.pc]? = some b) (st : s.stack = o.stack) :
    parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack = .call (h.message ρ) ∧
    EVM.slice (EVM.slice p.cpu.memory 0 ((h.message ρ).memorySize p.cpu.memory)) (o.off.den ρ) h.n = h.sent.data.den ρ := by
  constructor
  · rw [here,at_.stack,st,Option.getD_some,h.parsed wf path op]
  · exact (h.spans at_ wf path).1.symm

end Placed

/-! ### What comes back -/

/-- The valuation after the answer number `id`. -/
def Val.hears (ρ : Val) (id : Nat) (k : Journal) (ok size : Nat) (reply rest : EVM.Bytes)
    (u : String → List Nat → Nat := fun _ _ => 0) : Val := {ρ with
  state := fun i => if i = id then u else ρ.state i
  world := fun i => if i = id then k else ρ.world i
  var := fun i => if i = id then ok else if i = id+1 then size else ρ.var i
  reply := fun i => if i = id then reply else if i = id+1 then rest else ρ.reply i}

section
variable {ρ : Val} {id : Nat} {k : Journal} {ok size : Nat} {reply rest : EVM.Bytes} {u : String → List Nat → Nat}

omit H in
theorem Val.hears_agree (pos : 0 < id) : Agree id ρ (ρ.hears id k ok size reply rest u) :=
  ⟨pos,rfl,rfl,fun _ lt => ite_eq_right (Nat.ne_of_lt lt),
    fun i lt => (ite_eq_right (Nat.ne_of_lt lt)).trans (ite_eq_right (show i ≠ id+1 by omega)),
    fun i lt => (ite_eq_right (Nat.ne_of_lt lt)).trans (ite_eq_right (show i ≠ id+1 by omega)),
    fun _ lt => ite_eq_right (Nat.ne_of_lt lt),rfl⟩

omit H in
theorem Val.WF.hears (wf : ρ.WF) (pos : 0 < id) (a : ok < modulus) (b : size < modulus)
    (c : reply.length < 2^64) (d : rest.length < 2^64)
    (store : ∀ x, x < modulus → k.ledger.state.current ρ.frame.owner x < modulus)
    (brief : ∀ x, x < modulus → k.ledger.state.transient ρ.frame.owner x < modulus)
    (rich : k.ledger.balance ρ.frame.owner < modulus) :
    (ρ.hears id k ok size reply rest u).WF := by
  have base : (ρ.hears id k ok size reply rest u).base = ρ.base := (Val.hears_agree pos).base
  refine ⟨wf.gas,wf.value,by rw [base]; exact wf.funds,fun b => ?_,wf.short,fun i => ?_,fun i => ?_,fun e x lt => ?_,fun e x lt => ?_,fun e => ?_⟩
  · cases b with
    | data => exact wf.size .data
    | code => unfold Val.buf; rw [base]; exact wf.size .code
    | reply i =>
      change (if i = id then reply else if i = id+1 then rest else ρ.reply i).length < _
      split
      · exact Nat.lt_trans c (by decide)
      split
      · exact Nat.lt_trans d (by decide)
      · exact wf.size (.reply i)
  · change (if i = id then reply else if i = id+1 then rest else ρ.reply i).length < _
    split
    · exact c
    split
    · exact d
    · exact wf.heard i
  · change (if i = id then ok else if i = id+1 then size else ρ.var i) < _
    split
    · exact a
    split
    · exact b
    · exact wf.var i
  · change (if e = id then k else ρ.world e).ledger.state.current ρ.frame.owner x < _
    split
    · exact store x lt
    · exact wf.store e x lt
  · change (if e = id then k else ρ.world e).ledger.state.transient ρ.frame.owner x < _
    split
    · exact brief x lt
    · exact wf.tstore e x lt
  · change (if e = id then k else ρ.world e).ledger.balance ρ.frame.owner < _
    split
    · exact rich
    · exact wf.rich e

omit H in
theorem put_get {m d : EVM.Bytes} {off : Nat} (fit : off + d.length ≤ m.length) (i : Nat) :
    (put m off d)[i]? = if off ≤ i ∧ i < off + d.length then d[i-off]? else m[i]? := by
  unfold put
  split
  · next e =>
    rw [List.isEmpty_iff.mp e,ite_eq_right (by simp)]
  · rw [List.getElem?_append,List.getElem?_append]
    simp only [List.length_append,slice_length,slice_get,Nat.zero_add,List.getElem?_drop]
    by_cases a : i < off
    · rw [ite_eq_left (by omega),ite_eq_left a,ite_eq_left a,ite_eq_right (by omega),
        List.getElem?_eq_getElem (by omega)]; rfl
    by_cases b : i < off + d.length
    · rw [ite_eq_left b,ite_eq_right a,ite_eq_left (by omega)]
    · rw [ite_eq_right b,ite_eq_right (by omega),show off + d.length + (i - (off + d.length)) = i by omega]

omit H in
theorem put_length {m d : EVM.Bytes} {off : Nat} (fit : off + d.length ≤ m.length) :
    (put m off d).length = m.length := by
  unfold put
  split
  · rfl
  · simp only [List.length_append,slice_length,List.length_drop]; omega

omit H in
/-- Writing back what is there changes nothing. -/
theorem put_back {m d : EVM.Bytes} {off n : Nat} (fit : off + n ≤ m.length) (le : d.length ≤ n) :
    put m off (slice (put m off d) off n) = put m off d := by
  apply List.ext_getElem?
  intro i
  rw [put_get (by rw [slice_length]; exact fit),slice_length,slice_get]
  have len := put_length (m := m) (d := d) (off := off) (by omega)
  by_cases a : off ≤ i ∧ i < off + n
  · rw [ite_eq_left a,ite_eq_left (by omega),show off + (i-off) = i by omega,
      List.getElem?_eq_getElem (by omega)]; rfl
  · rw [ite_eq_right a,put_get (by omega),ite_eq_right (by omega)]

omit H in
theorem slices (xs : EVM.Bytes) (w : Nat) :
    (List.range w).flatMap (fun i => slice xs (32*i) 32) = slice xs 0 (32*w) := by
  induction w with
  | zero => simp [slice]
  | succ w ih =>
    rw [List.range_succ,List.flatMap_append,ih,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_append,slice_length,slice_get,slice_get,slice_get]
    by_cases a : i < 32*w
    · rw [ite_eq_left a,ite_eq_left a,ite_eq_left (by omega)]
    · rw [ite_eq_right a,show 0+i = i by omega,show 32*w+(i-32*w) = i by omega]
      by_cases b : i < 32*(w+1)
      · rw [ite_eq_left b,ite_eq_left (by omega)]
      · rw [ite_eq_right b,ite_eq_right (by omega)]

omit H in
private theorem flatMap_same {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,h a List.mem_cons_self,ih fun x m => h x (List.mem_cons_of_mem _ m)]

omit H in
theorem slice_read (xs : EVM.Bytes) (off : Nat) : write 32 (read 32 (xs.drop off)) = slice xs off 32 := by
  rw [← read_slice,write_read _ _ (slice_length _ _ _)]

/-- The output range after a call. -/
theorem heard_den {σ : Val} {m d : EVM.Bytes} {off w : Nat} (fit : off + 32*w ≤ m.length) (small : 32*w < modulus)
    (a : σ.reply id = d) (b : σ.reply (id+1) = slice (put m off (d.take (32*w))) off (32*w)) :
    (heard id w).den σ = slice (put m off (d.take (32*w))) off (32*w) := by
  generalize e : slice (put m off (d.take (32*w))) off (32*w) = raw at b ⊢
  have len : raw.length = 32*w := by rw [← e,slice_length]
  have whole := slices raw w
  rw [← len,slice_all] at whole
  rw [← whole]
  unfold heard Mem.den
  rw [List.flatMap_map]
  refine flatMap_same fun i mem => ?_
  have lt := List.mem_range.mp mem
  have cond : (W.mkBin .lt (.size (.reply id)) (.lit (32*(i+1)))).den σ = flag (d.length < 32*(i+1)) := by
    rw [W.mkBin_den,W.den,W.den,Nat.mod_eq_of_lt (by omega),show σ.buf (.reply id) = d from a]
    rfl
  have word : (W.ite (W.mkBin .lt (.size (.reply id)) (.lit (32*(i+1)))) (.word (.reply (id+1)) (32*i))
      (.word (.reply id) (32*i))).den σ = read 32 (raw.drop (32*i)) := by
    rw [W.den,cond,W.den,W.den,show σ.buf (.reply id) = d from a,show σ.buf (.reply (id+1)) = raw from b]
    by_cases long : 32*(i+1) ≤ d.length
    · rw [ite_eq_left ((flag_zero _).mpr (Nat.not_lt.mpr long)),← read_slice,← read_slice raw]
      congr 1
      apply List.ext_getElem?
      intro j
      rw [slice_get,slice_get]
      split
      · next near =>
        rw [← e,slice_get,ite_eq_left (by omega),put_get (by rw [List.length_take]; omega),
          List.length_take,ite_eq_left (by omega),List.getElem?_take,ite_eq_left (by omega),
          show off + (32*i+j) - off = 32*i+j by omega]
        rfl
      · rfl
    · exact ite_eq_right fun z => long (Nat.not_lt.mp ((flag_zero _).mp z))
  change slice (write 32 (W.den σ _)) 0 32 = _
  rw [word,slice_read]
  have := slice_all (slice raw (32*i) 32)
  rwa [slice_length] at this

end

/-! ### After the call -/

/-- What the frame relies on: the other contract has not changed the account, except
for the storage if the methods `ms` were open. -/
structure Calm (me : Address) (ms : List String) (j k : Journal) : Prop where
  code : k.ledger.code me = j.ledger.code me
  store : ms = [] → k.ledger.state.current me = j.ledger.state.current me
  words : ms ≠ [] → ∀ x, x < modulus → k.ledger.state.current me x < modulus
  brief : k.ledger.state.transient me = j.ledger.state.transient me
  time : k.ledger.state.timestamp = j.ledger.state.timestamp
  depth : k.depth = j.depth
  warm : ∀ x, j.warmSlot me x = true → k.warmSlot me x = true

omit H in
theorem over_either [Hash] {ρ : Val} (ws : Writes) (x : Nat) :
    (∃ v, ∀ f, Writes.over ρ ws f x = v) ∨ ∀ f, Writes.over ρ ws f x = f x := by
  induction ws with
  | nil => exact .inr fun _ => rfl
  | cons w ws ih =>
    by_cases same : x = w.1.den ρ
    · exact .inl ⟨w.2.den ρ,fun _ => ite_eq_left same⟩
    · have to (f) : Writes.over ρ (w :: ws) f x = Writes.over ρ ws f x := ite_eq_right same
      exact ih.imp (fun ⟨v,h⟩ => ⟨v,fun f => (to f).trans (h f)⟩) fun h f => (to f).trans (h f)

omit H in
/-- Writing the same list again changes nothing. -/
theorem over_twice [Hash] {ρ : Val} (ws : Writes) (f : Nat → Nat) : ws.over ρ (ws.over ρ f) = ws.over ρ f := by
  funext x
  rcases over_either (ρ := ρ) ws x with ⟨v,h⟩ | h
  · rw [h,h]
  · exact h _

theorem over_lt {ρ : Val} (wf : ρ.WF) {f : Nat → Nat} (h : ∀ x, x < modulus → f x < modulus) (ws : Writes) :
    ∀ x, x < modulus → ws.over ρ f x < modulus := by
  induction ws with
  | nil => exact h
  | cons w ws ih =>
    intro x lt
    change (if x = w.1.den ρ then w.2.den ρ else _) < _
    split
    · exact W.den_lt wf _
    · exact ih x lt

namespace Placed
variable {o : Operands} {ρ : Val} (h : Placed o s cost t)

/-- The valuation after the answer `b`. -/
def answer (ρ : Val) (q : Process) (ok : Bool) (u : String → List Nat → Nat) : Val :=
  ρ.hears s.vars q.journal (if ok then 1 else 0) (q.journal.ledger.code (o.target.address ρ)).length q.returnData
    (EVM.slice q.cpu.memory (o.out.den ρ) (32*h.words)) u

theorem words_few : 32*h.words < 2^64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 32 h.few) (by decide)

theorem words_lt : 32*h.words < modulus := Nat.lt_trans h.words_few (by decide)

theorem fits (some_ : h.words ≠ 0) (b : EVM.Bytes) : o.out.den ρ + 32*h.words ≤ (h.message ρ).memorySize b := by
  have := (reached_le b (o.off.den ρ) h.n (o.out.den ρ) (32*h.words)).2.2
  rwa [show endOf (o.out.den ρ) (32*h.words) = o.out.den ρ + 32*h.words from ite_eq_right (by omega)] at this

/-- The input is the same under a valuation that agrees on everything known so far. -/
theorem data_same (at_ : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) (scope : s.within s.vars = true) (st : s.stack = o.stack)
    {σ : Val} (agree : Agree s.vars ρ σ) (wf' : σ.WF) : h.data.den σ = h.data.den ρ := by
  have scope_ := scope
  simp only [Sym.within,Bool.and_eq_true] at scope_
  have stack := scope_.1.1.1.1.1.1.1.1.1.1.1.2
  rw [st] at stack
  have off : o.off.den σ = o.off.den ρ :=
    agree.den (List.all_eq_true.mp stack _ (by unfold Operands.stack; split <;> simp))
  have a := (h.spans at_ wf path).1.trans (slice_grown (reached_le ..).1 _ _)
  have b := (h.spans (agree.at_ scope at_) wf' (agree.holds scope path)).1.trans (slice_grown (reached_le ..).1 _ _)
  rw [a,b,off]

/-- The memory after the answer. -/
theorem remains (at_ : At ρ s p) (path : s.holds ρ) (scope : s.within s.vars = true) (st : s.stack = o.stack)
    {σ : Val} (agree : Agree s.vars ρ σ) (wf' : σ.WF) {r : EVM.Bytes} (reply : σ.reply s.vars = r) {q : EVM.Bytes}
    (after_ : q = put (slice p.cpu.memory 0 ((h.message ρ).memorySize p.cpu.memory)) (o.out.den ρ) (r.take (32*h.words)))
    (range : σ.reply (s.vars+1) = slice q (o.out.den ρ) (32*h.words)) : h.space.Is σ q := by
  have scope_ := scope
  simp only [Sym.within,Bool.and_eq_true,decide_eq_true_eq] at scope_
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨stack,mem⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := scope_
  have stack := stack.2
  rw [st] at stack
  have inside (w : W) (m : w ∈ o.stack) : w.den σ = w.den ρ := agree.den (List.all_eq_true.mp stack w m)
  have out := inside o.out (by unfold Operands.stack; split <;> simp)
  have off := inside o.off (by unfold Operands.stack; split <;> simp)
  have is_ := (h.spans (agree.at_ scope at_) wf' (agree.holds scope path)).2.1
  have same : (h.message σ).memorySize p.cpu.memory = (h.message ρ).memorySize p.cpu.memory := by
    unfold Message.memorySize message; rw [off,out]
  rw [same,out] at is_
  have whole := slice_length p.cpu.memory 0 ((h.message ρ).memorySize p.cpu.memory)
  by_cases none_ : h.words = 0
  · rw [none_] at is_ after_
    rw [after_]; exact is_
  · have fit := h.fits (ρ := ρ) none_ p.cpu.memory
    rwa [heard_den (m := slice p.cpu.memory 0 ((h.message ρ).memorySize p.cpu.memory)) (d := r) (off := o.out.den ρ)
        (by rw [whole]; exact fit) h.words_lt reply (by rw [range,after_]),
      put_back (by rw [whole]; exact fit) (by rw [List.length_take]; omega),← after_] at is_

theorem _root_.Hence.Core.Exec.Sym.manned_den {j : Journal} (l : Links ρ s j) (wf : ρ.WF) (path : s.holds ρ) {a : W} (h : s.manned a = true) :
    j.ledger.code (a.address ρ) ≠ [] := by
  unfold Sym.manned at h
  rcases (Bool.or_eq_true ..).mp h with h | h
  · have yes : (W.codeSize s.outer a).den ρ ≠ 0 := W.decided_den wf path (of_decide_eq_true h)
    rw [W.den,Val.codeSize,← l.code] at yes
    exact fun none_ => yes (by rw [show j.ledger.code (Fin.ofNat _ (a.den ρ)) = [] from none_]; rfl)
  · split at h
    · next i e =>
      have yes : (W.var i).den ρ ≠ 0 := W.decided_den wf path (of_decide_eq_true h)
      unfold Sym.answerer at e
      split at e
      · next x xs sent =>
        split at e
        · next same =>
          cases e
          have size := (l.peer x (by rw [sent]; rfl) same.2).2
          rw [W.den,size,same.1] at yes
          exact fun none_ => yes (by rw [none_]; rfl)
        · cases e
      · cases e
    · cases h

theorem returns (at_ : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) (pos : 0 < s.vars) (st : s.stack = o.stack)
    (scope : s.within s.vars = true) (own : ρ.frame.codeAt = ρ.frame.owner) {b : Outcome} {q : Process}
    (done : q = finishCall (ticket p (h.message ρ)) b)
    (calm : Calm ρ.frame.owner (o.outside.open_ o.static s) p.journal q.journal) (u : String → List Nat → Nat)
    (stays : p.journal.ledger.code (o.target.address ρ) ≠ [] → q.journal.ledger.code (o.target.address ρ) ≠ [])
    (peer : q.journal.warm (o.target.address ρ) = true)
    (sized : (q.journal.ledger.code (o.target.address ρ)).length < modulus)
    (size : (World.Calls.data b.exit).length < 2^64) (rich : q.journal.ledger.balance ρ.frame.owner < modulus) :
    Agree s.vars ρ (h.answer ρ q b.exit.success u) ∧ (h.answer ρ q b.exit.success u).WF ∧
      h.after.holds (h.answer ρ q b.exit.success u) ∧ At (h.answer ρ q b.exit.success u) h.after q := by
  generalize e : h.answer ρ q b.exit.success u = σ
  have agree : Agree s.vars ρ σ := e ▸ Val.hears_agree pos
  have links := agree.links scope at_.links
  have scope_ := scope
  simp only [Sym.within,Bool.and_eq_true,decide_eq_true_eq] at scope_
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨stack,mem⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := scope_
  have stack := stack.2
  rw [st] at stack
  have target : o.target.within s.vars = true := by
    refine List.all_eq_true.mp stack _ ?_
    unfold Operands.stack; split <;> simp
  have rest : o.rest.all (W.within s.vars) = true := by
    refine List.all_eq_true.mpr fun w m => List.all_eq_true.mp stack _ ?_
    unfold Operands.stack; split <;> simp [m]
  have addr : o.target.address σ = o.target.address ρ := by unfold W.address; rw [agree.den target]
  have ok : σ.var s.vars = if b.exit.success then 1 else 0 := by rw [← e]; exact ite_eq_left rfl
  have code : σ.var (s.vars+1) = (q.journal.ledger.code (o.target.address ρ)).length := by
    rw [← e]; exact (ite_eq_right (by omega)).trans (ite_eq_left rfl)
  have reply : σ.reply s.vars = q.returnData := by rw [← e]; exact ite_eq_left rfl
  have range : σ.reply (s.vars+1) = EVM.slice q.cpu.memory (o.out.den ρ) (32*h.words) := by
    rw [← e]; exact (ite_eq_right (by omega)).trans (ite_eq_left rfl)
  have world : σ.world s.vars = q.journal := by rw [← e]; exact ite_eq_left rfl
  have frame : σ.frame = ρ.frame := agree.frame
  have data_ : q.returnData = World.Calls.data b.exit := by rw [done]; rfl
  have memory_ : q.cpu.memory = EVM.put (EVM.slice p.cpu.memory 0 ((h.message ρ).memorySize p.cpu.memory)) (o.out.den ρ)
      (q.returnData.take (32*h.words)) := by
    rw [data_,done]; rfl
  have wf' : σ.WF := by
    rw [← e]
    refine wf.hears pos (by split <;> decide) sized (by rw [data_]; exact size)
      (by rw [slice_length]; exact h.words_few) ?_ ?_ rich
    · by_cases shut : o.outside.open_ o.static s = []
      · rw [calm.store shut,at_.links.store]; exact over_lt wf (wf.store s.epoch) _
      · exact calm.words shut
    · rw [calm.brief,at_.links.tstore]; exact over_lt wf (wf.tstore s.epoch) _
  refine ⟨agree,wf',?_,?_⟩
  · intro f m
    rcases List.mem_cons.mp m with rfl | m
    · change Bin.eval .lt (W.den σ (.var s.vars)) (W.den σ (.lit 2)) ≠ 0
      rw [W.den,W.den,ok]
      split <;> decide
    rcases List.mem_append.mp m with m | m
    · unfold Sym.manning at m
      split at m
      · next yes =>
        cases List.mem_singleton.mp m
        change W.den σ (.var (s.vars+1)) ≠ 0
        rw [W.den,code]
        exact fun none_ => stays (Sym.manned_den at_.links wf path yes) (List.length_eq_zero_iff.mp none_)
      · cases m
    · exact agree.holds scope path f m
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [frame,done]
      exact regas at_.env _
    · rw [done]; exact congrArg (·+1) at_.pc
    · rw [done]
      change (if b.exit.success then 1 else 0) :: o.rest.map (W.den ρ) = W.den σ (.var s.vars) :: o.rest.map (W.den σ)
      rw [W.den,ok,agree.words rest]
    · exact h.remains at_ path scope st agree wf' reply memory_ range
    · exact reply.symm
    · constructor
      · change _ = (σ.world s.vars).ledger.code; rw [world]
      · rw [frame,own,calm.code,← own,at_.links.body,agree.base]
      · rw [calm.time,links.time]
      · rw [calm.depth,links.depth]
      · change _ = (σ.world s.vars).ledger.balance; rw [world]
      · change _ = (σ.world s.vars).ledger.nonce; rw [world]
      · intro a _
        change _ = (σ.world s.vars).ledger.state.current a ∧ _ = (σ.world s.vars).ledger.state.transient a
        rw [world]; exact ⟨rfl,rfl⟩
      · by_cases shut : o.outside.open_ o.static s = []
        · have a : h.after.writes = s.writes := by unfold after; rw [shut]; rfl
          have b : h.after.epoch = s.epoch := by unfold after; rw [shut]; rfl
          rw [a,b,frame,calm.store shut,← frame,links.store]
        · have no : (o.outside.open_ o.static s).isEmpty = false := by simpa using shut
          have a : h.after.writes = [] := by unfold after; simp only [no]; rfl
          have b : h.after.epoch = s.vars := by unfold after; simp only [no]; rfl
          rw [a,b]
          change _ = (σ.world s.vars).ledger.state.current σ.frame.owner
          rw [world]
      · rw [frame,calm.brief,← frame,links.tstore]
        by_cases shut : o.outside.open_ o.static s = []
        · have b : h.after.epoch = s.epoch := by unfold after; rw [shut]; rfl
          rw [b]; rfl
        · have no : (o.outside.open_ o.static s).isEmpty = false := by simpa using shut
          have b : h.after.epoch = s.vars := by unfold after; simp only [no]; rfl
          have e : σ.tstore s.vars = s.twrites.over σ (σ.tstore s.epoch) := by
            change (σ.world s.vars).ledger.state.transient σ.frame.owner = _
            rw [world,frame,calm.brief,← frame,links.tstore]
          rw [b,e]
          exact (over_twice _ _).symm
      · change _ = (σ.world s.vars).ledger.state.logs ++ []
        rw [world,List.append_nil]
      · intro k m
        rw [frame]
        exact calm.warm _ (by rw [← frame]; exact links.warm k m)
      · exact links.asks
      · intro x m _
        cases m
        change _ = true ∧ σ.var (s.vars+1) = (_ : List _).length
        rw [show (h.sent).target = o.target from rfl,addr]
        exact ⟨peer,code⟩

omit H in
/-- Four bytes of a word. -/
theorem read_part {off : Nat} (low : off ≤ 28) (v : Nat) : EVM.read 4 ((write 32 v).drop off) = v / 256^(28-off) % 256^4 := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le low
  have parts : write 32 v = write off (v / 256^(4+k)) ++ (write 4 (v / 256^k) ++ write k v) := by
    rw [← write_append,← write_append,show off+(4+k) = 32 by omega]
  rw [parts,List.drop_left' (write_length off _),read_append 4 _ _ (Nat.le_of_eq (write_length 4 _).symm),EVM.read_write,
    show 28-off = k by omega]

/-- The input of a library as bytes. -/
theorem _root_.Hence.Core.Exec.Help.args_den {a : Help} {m : Mem} {args : List W} (wf : ρ.WF) (h : a.args m = some args) :
    EVM.read 4 (m.den ρ) = a.selector ∧ args.map (W.den ρ) = Abi.head (m.den ρ) a.inputs := by
  unfold Help.args at h
  split at h
  · next w off first =>
    split at h
    · next sel =>
      obtain ⟨low,sel⟩ := sel
      constructor
      · have front := congrArg (Mem.den ρ) first
        rw [Mem.slice_den] at front
        have : (Mem.den ρ [⟨.word w,off,4⟩]) = EVM.slice (write 32 (w.den ρ)) off 4 := by
          simp only [Mem.den,List.flatMap_cons,List.flatMap_nil,List.append_nil,Chunk.den,Src.den]
        rw [this] at front
        have read4 (xs : EVM.Bytes) : EVM.read 4 (EVM.slice xs 0 4) = EVM.read 4 xs := by
          have := read_slice (n := 4) xs 0
          rwa [List.drop_zero] at this
        rw [← read4,front,read_slice,read_part low]
        cases e : w.num? with
        | none => rw [e] at sel; contradiction
        | some v =>
          rw [e] at sel
          rw [num_den e]
          simpa using sel
      · unfold Abi.head
        have : ∀ (is : List Nat) (xs : List W), is.mapM (fun i => (m.slice (4+32*i) 32).toWord) = some xs →
            xs.map (W.den ρ) = is.map fun i => EVM.read 32 ((m.den ρ).drop (4+32*i)) := by
          intro is
          induction is with
          | nil => intro xs h; cases h; rfl
          | cons i is ih =>
            intro xs h
            simp only [List.mapM_cons,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
            obtain ⟨x,hx,xs,hxs,rfl⟩ := h
            rw [List.map_cons,List.map_cons,ih xs hxs,← Mem.toWord_read wf hx,Mem.slice_den,read_slice]
        exact this _ _ h
    · contradiction
  · contradiction

/-- After a library everything is as before, except for the answer and what is known about it. -/
theorem quiet_returns {a : Help} {args : List W} (at_ : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) (pos : 0 < s.vars)
    (st : s.stack = o.stack) (scope : s.within s.vars = true) {b : Outcome} {q : Process}
    (done : q = finishCall (ticket p (h.message ρ)) b)
    (calm : Calm ρ.frame.owner [] p.journal q.journal) (same : q.journal.ledger = p.journal.ledger)
    (warm : ∀ x, p.journal.warm x = true → q.journal.warm x = true)
    (sized : (q.journal.ledger.code (o.target.address ρ)).length < modulus)
    (size : (World.Calls.data b.exit).length < 2^64) (rich : q.journal.ledger.balance ρ.frame.owner < modulus)
    (args_ : a.args h.data = some args)
    (says : a.fact.holds ((if b.exit.success then 1 else 0) :: q.returnData.length ::
      ((List.range a.outputs).map fun i => EVM.read 32 (q.returnData.drop (32*i))) ++
        Abi.head (h.data.den ρ) a.inputs) 0)
    (known : ∀ w ∈ args, w.within s.vars = true) :
    let σ := h.answer ρ q b.exit.success fun _ _ => 0
    Agree s.vars ρ σ ∧ σ.WF ∧ (h.quiet a args).holds σ ∧ At σ (h.quiet a args) q := by
  dsimp only
  generalize e : h.answer ρ q b.exit.success (fun _ _ => 0) = σ
  have agree : Agree s.vars ρ σ := e ▸ Val.hears_agree pos
  have links := agree.links scope at_.links
  have scope_ := scope
  simp only [Sym.within,Bool.and_eq_true,decide_eq_true_eq] at scope_
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨stack,mem⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := scope_
  have stack := stack.2
  rw [st] at stack
  have rest : o.rest.all (W.within s.vars) = true := by
    refine List.all_eq_true.mpr fun w m => List.all_eq_true.mp stack _ ?_
    unfold Operands.stack; split <;> simp [m]
  have ok : σ.var s.vars = if b.exit.success then 1 else 0 := by rw [← e]; exact ite_eq_left rfl
  have reply : σ.reply s.vars = q.returnData := by rw [← e]; exact ite_eq_left rfl
  have range : σ.reply (s.vars+1) = EVM.slice q.cpu.memory (o.out.den ρ) (32*h.words) := by
    rw [← e]; exact (ite_eq_right (by omega)).trans (ite_eq_left rfl)
  have frame : σ.frame = ρ.frame := agree.frame
  have data_ : q.returnData = World.Calls.data b.exit := by rw [done]; rfl
  have memory_ : q.cpu.memory = EVM.put (EVM.slice p.cpu.memory 0 ((h.message ρ).memorySize p.cpu.memory)) (o.out.den ρ)
      (q.returnData.take (32*h.words)) := by
    rw [data_,done]; rfl
  have wf' : σ.WF := by
    rw [← e]
    refine wf.hears pos (by split <;> decide) sized (by rw [data_]; exact size)
      (by rw [slice_length]; exact h.words_few) ?_ ?_ rich
    · rw [calm.store rfl,at_.links.store]; exact over_lt wf (wf.store s.epoch) _
    · rw [calm.brief,at_.links.tstore]; exact over_lt wf (wf.tstore s.epoch) _
  refine ⟨agree,wf',?_,?_⟩
  · intro f m
    rcases List.mem_cons.mp m with rfl | m
    · change a.fact.holds ((a.words s.vars args).map (W.den σ)) 0
      unfold Help.words
      have results : ((List.range a.outputs).map fun i => W.word (.reply s.vars) (32*i)).map (W.den σ) =
          (List.range a.outputs).map fun i => EVM.read 32 (q.returnData.drop (32*i)) := by
        rw [List.map_map]
        refine List.map_congr_left fun i _ => ?_
        rw [Function.comp_apply,W.den,Val.buf,reply]
      have inputs : args.map (W.den σ) = Abi.head (h.data.den ρ) a.inputs := by
        rw [← (Help.args_den wf args_).2]
        exact List.map_congr_left fun w m => agree.den (known w m)
      rw [List.cons_append,List.cons_append,List.map_cons,List.map_cons,List.map_append,results,inputs,W.den,ok,W.den,Val.buf,reply]
      exact says
    rcases List.mem_cons.mp m with rfl | m
    · change Bin.eval .lt (W.den σ (.var s.vars)) (W.den σ (.lit 2)) ≠ 0
      rw [W.den,W.den,ok]
      split <;> decide
    · exact agree.holds scope path f m
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [frame,done]
      exact regas at_.env _
    · rw [done]; exact congrArg (·+1) at_.pc
    · rw [done]
      change (if b.exit.success then 1 else 0) :: o.rest.map (W.den ρ) = W.den σ (.var s.vars) :: o.rest.map (W.den σ)
      rw [W.den,ok,agree.words rest]
    · exact h.remains at_ path scope st agree wf' reply memory_ range
    · exact reply.symm
    · obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := links
      refine ⟨by rw [same]; exact h1,by rw [same]; exact h2,by rw [same]; exact h3,calm.depth.trans h4,by rw [same]; exact h5,
        by rw [same]; exact h6,by rw [same]; exact h7,by rw [same]; exact h8,by rw [same]; exact h9,by rw [same]; exact h10,
        fun k m => ?_,h12,fun x m n => ?_⟩
      · rw [frame]; exact calm.warm _ (by rw [← frame]; exact h11 k m)
      · obtain ⟨w,c⟩ := h13 x m n
        exact ⟨warm _ w,by rw [same]; exact c⟩

end Placed

end Hence.Core.Exec
