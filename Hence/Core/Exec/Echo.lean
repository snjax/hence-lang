import Hence.Core.Exec.Call
import Hence.Core.Sound.Machine

/-! A call of address 4, which the machine answers itself: it gives back what it was sent. Nobody else runs, so all that
changes is the memory. Too little gas is no answer, and then the next instruction fails. -/
namespace Hence.Core.Exec
open EVM World World.Execution
open World.Calls hiding data

set_option maxRecDepth 4000

variable {c : Code} {s t : Sym} {cost : Nat}

/-- What the executor has checked before it goes on after such a call. -/
structure Echoed (o : Operands) (s : Sym) (cost : Nat) (t : Sym) where
  n : Nat
  m : Nat
  /-- What is sent, and the memory afterwards with what this adds to its price. -/
  data : Mem
  space : Space
  toll : Nat
  size : o.size.count s.path = some n
  room : o.room.count s.path = some m
  sends : ∃ u g, s.span o.off n o.out [] = some (data,u,g)
  span : ∃ d, s.span o.off n o.out (data.slice 0 m) = some (d,space,toll)
  whole : m ≤ n
  small : n ≤ echoed
  fuel : ∃ x, s.fuel = some x ∧ o.gas = .var x
  target : o.target.num? = some 4
  free : o.static = true ∨ o.value.num? = some 0
  alone : o.outside.help s.pc = none
  price : cost = toll + 2600 + (15+3*words n)
  after : t = {(s.step (.lit 1 :: o.rest)).laid space with ret := some s.vars, vars := s.vars+2, fuel := none}

theorem Operands.echoes {o : Operands} (h : o.run s = .copy cost t) : Nonempty (Echoed o s cost t) := by
  unfold Operands.run symCall at h
  split at h
  · unfold symAid at h
    dsimp only at h
    repeat' first
      | contradiction
      | split at h
  next here =>
  split at h
  case isFalse =>
    repeat' first
      | contradiction
      | split at h
  next to =>
  unfold symEcho at h
  split at h
  · contradiction
  next fuel =>
  split at h
  · next n m hn hm =>
    split at h
    · contradiction
    next ok =>
    split at h
    · contradiction
    split at h
    · contradiction
    next sent u g first =>
    split at h
    · contradiction
    next d t g' second =>
    simp only [Move.copy.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨⟨n,m,sent,t,g',hn,hm,⟨_,_,first⟩,⟨_,second⟩,by omega,by omega,?_,to.1,to.2,Option.eq_none_iff_forall_ne_some.mpr fun a e => here a e,rfl,rfl⟩⟩
    cases e : s.fuel with
    | none => rw [e] at fuel; exact absurd nofun fuel
    | some x => rw [e] at fuel; exact ⟨x,rfl,by simpa [eq_comm] using fuel⟩
  · contradiction

variable [H : Hash] {p q : Process} {ρ : Val}

/-- The instruction here is a test, POP, PUSH, DUP or SWAP. It costs at least 2 gas. -/
def Code.weighs (c : Code) (pc : Nat) : Bool :=
  (c.byte pc).any fun b => b.toNat = 0x15 || b.toNat = 0x50 || 0x60 ≤ b.toNat && b.toNat ≤ 0x9f

omit H in
theorem pure_weighs {code : EVM.Bytes} {i : Input} {f : EVM.Frame} {n : Nat} (op : (code[f.pc]?.getD 0).toNat = n)
    (weighs : (n = 0x15 ∨ n = 0x50) ∨ 0x60 ≤ n ∧ n ≤ 0x9f) :
    EVM.step code i f = .exception ∨ ∃ g f', EVM.step code i f = .next g f' ∧ 2 ≤ g := by
  rcases weighs with (rfl | rfl) | ⟨lo,hi⟩
  · unfold EVM.step
    dsimp only
    rw [op]
    cases f.stack with
    | nil => exact .inl rfl
    | cons x r => exact .inr ⟨_,_,rfl,by decide⟩
  · unfold EVM.step
    dsimp only
    rw [op]
    cases f.stack with
    | nil => exact .inl rfl
    | cons x r => exact .inr ⟨_,_,rfl,by decide⟩
  by_cases push : n ≤ 0x7f
  · exact .inr ⟨_,_,pure_push op lo push,by decide⟩
  unfold EVM.step
  dsimp only
  rw [op]
  split <;> first | omega | skip
  rw [width_other (by omega),ite_eq_right (by decide)]
  split
  · split
    · exact .inr ⟨_,_,rfl,by decide⟩
    · exact .inl rfl
  split
  · split
    · exact .inr ⟨_,_,rfl,by decide⟩
    · exact .inl rfl
  · omega

/-- With at most 1 gas such an instruction fails. -/
theorem weighs_fails (weighs : c.weighs q.cpu.pc = true) (img : c.For (image q)) (low : q.env.gas ≤ 1) :
    Execution.step q = .halt .exception 0 := by
  unfold Code.weighs at weighs
  cases at_ : c.byte q.cpu.pc with
  | none => rw [at_] at weighs; cases weighs
  | some b =>
    rw [at_,Option.any_some] at weighs
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at weighs
    have here : ((image q)[q.cpu.pc]?.getD 0).toNat = b.toNat := by rw [img.at_ at_]; rfl
    rw [Execution.step,EVM.Storage.step]
    rcases pure_weighs (i := Pure.input q.env) here weighs with e | ⟨g,f,e,least⟩ <;> rw [e]
    dsimp only
    unfold advance
    exact ite_eq_left (.inl (by omega))

namespace Echoed
variable {o : Operands} (h : Echoed o s cost t)

def message (ρ : Val) : Message := ⟨if o.static then .staticCall else .call (o.value.den ρ),
  o.target.address ρ,o.gas.den ρ,o.off.den ρ,h.n,o.out.den ρ,h.m,o.rest.map (W.den ρ)⟩

theorem parsed (wf : ρ.WF) (path : s.holds ρ) {b : UInt8} (op : b.toNat = o.opcode) :
    parse b (o.stack.map (W.den ρ)) = .call (h.message ρ) := by
  have c := W.count_den wf path h.size
  have e := W.count_den wf path h.room
  unfold parse message
  unfold Operands.opcode at op
  unfold Operands.stack
  rw [op]
  cases x : o.static <;> simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,c,e] <;> rfl

theorem kind (ρ : Val) : (h.message ρ).kind = .call 0 ∨ (h.message ρ).kind = .staticCall := by
  unfold message
  cases x : o.static with
  | true => exact .inr rfl
  | false =>
    have := h.free.resolve_left (by rw [x]; nofun)
    exact .inl (congrArg Kind.call (num_den this))

theorem transfer (ρ : Val) : (h.message ρ).transfer = 0 := by
  unfold Message.transfer; rcases h.kind ρ with e | e <;> rw [e]

theorem place (ρ : Val) : (h.message ρ).target = 4 := by
  change Fin.ofNat _ (o.target.den ρ) = 4
  rw [num_den h.target]; rfl

/-- The bytes that go there. -/
theorem sent_den (at_ : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) :
    h.data.den ρ = EVM.slice (EVM.slice p.cpu.memory 0 ((h.message ρ).memorySize p.cpu.memory)) (o.off.den ρ) h.n := by
  obtain ⟨_,_,e⟩ := h.sends
  have := (Sym.span_den wf path at_.mem e).1
  rw [this,slice_grown (reached_le ..).1]
  exact (slice_grown (by unfold Message.memorySize EVM.words; omega) _ _).symm

/-- The memory afterwards. -/
theorem spans (at_ : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) :
    let k := (h.message ρ).memorySize p.cpu.memory
    h.space.Is ρ (put (slice p.cpu.memory 0 k) (o.out.den ρ) ((h.data.den ρ).take h.m)) ∧
      memCost k - memCost p.cpu.memory.length ≤ h.toll := by
  obtain ⟨_,e⟩ := h.span
  have := (Sym.span_den wf path at_.mem e).2
  rw [Mem.slice_size ρ,Mem.slice_den] at this
  have len : (h.data.den ρ).length = h.n := by rw [h.sent_den at_ wf path,slice_length]
  have le := h.whole
  rwa [slice_pad (Mem.den ρ h.data),List.drop_zero,show h.m - ((h.data.den ρ).length - 0) = 0 by omega,List.replicate_zero,List.append_nil] at this

/-- The valuation afterwards: it names the answer. -/
def answer (ρ : Val) : Val := ρ.hears s.vars ρ.base 1 0 (h.data.den ρ) []

/-- What the machine answers. -/
def echo (h : Echoed o s cost t) (p : Process) (ρ : Val) : Outcome :=
  let T := ticket p (h.message ρ)
  if T.child.gas < 15 + 3*words h.n then ⟨T.suspended.journal,.exception,0,[]⟩
  else ⟨T.suspended.journal,.returned (h.data.den ρ),T.child.gas - (15 + 3*words h.n),[]⟩

theorem overhead_le (at_ : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) : overhead p (h.message ρ) ≤ h.toll + 2600 := by
  have toll := (h.spans at_ wf path).2
  unfold overhead
  rw [h.transfer]
  dsimp only at toll ⊢
  rw [ite_eq_left (rfl : (0:Nat) = 0)]
  split <;> omega

theorem builtin (at_ : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) :
    (ticket p (h.message ρ)).builtin = some (h.echo p ρ) := by
  have data : (ticket p (h.message ρ)).child.data = h.data.den ρ := (h.sent_den at_ wf path).symm
  have len : (h.data.den ρ).length = h.n := by rw [h.sent_den at_ wf path,slice_length]
  have code : (ticket p (h.message ρ)).child.codeAt = 4 := h.place ρ
  unfold Ticket.builtin
  rw [ite_eq_left (show (ticket p (h.message ρ)).msg.kind = _ ∨ (ticket p (h.message ρ)).msg.kind = _ from h.kind ρ),data,code]
  unfold Calls.builtin
  rw [ite_eq_left (by decide),Option.map_some,len]
  unfold echo
  rfl

theorem begins (at_ : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) {b : UInt8} (op : b.toNat = o.opcode)
    (here : (image p)[p.cpu.pc]? = some b) (st : s.stack = o.stack) (rich : p.env.gas ≤ o.gas.den ρ)
    (shallow : 100 ≤ p.env.gas → p.journal.depth + 1 ≤ 1024) :
    beginCall p = if p.env.gas < overhead p (h.message ρ) then .exception
      else .answered (ticket p (h.message ρ)) (h.echo p ρ) := by
  have parsed : parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack = .call (h.message ρ) := by
    rw [here,at_.stack,st,Option.getD_some,h.parsed wf path op]
  rw [begin_parsed parsed,invoke_eq (by unfold message; cases o.static <;> nofun) (.inl (h.transfer ρ))]
  by_cases low : p.env.gas < overhead p (h.message ρ)
  · simp only [low,↓reduceIte]
  have cost : 100 ≤ overhead p (h.message ρ) := by have := Sound.overhead_least p (h.message ρ); omega
  have deep := shallow (by omega)
  have no : ¬ (p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < (h.message ρ).transfer) := by
    rw [h.transfer]; omega
  simp only [low,no,↓reduceIte]
  rw [h.builtin at_ wf path]

/-- With enough gas the state afterwards is the one that the executor goes on from. -/
theorem returns (at_ : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) (pos : 0 < s.vars) (st : s.stack = o.stack)
    (scope : s.within s.vars = true) (rich : ¬ (ticket p (h.message ρ)).child.gas < 15 + 3*words h.n) :
    Agree s.vars ρ (h.answer ρ) ∧ (h.answer ρ).WF ∧ t.holds (h.answer ρ) ∧
      At (h.answer ρ) t (finishCall (ticket p (h.message ρ)) (h.echo p ρ)) := by
  have len : (h.data.den ρ).length = h.n := by rw [h.sent_den at_ wf path,slice_length]
  have short : h.n < 2^64 := Nat.lt_of_le_of_lt h.small (by decide)
  have agree : Agree s.vars ρ (h.answer ρ) := Val.hears_agree pos
  have wf' : (h.answer ρ).WF := wf.hears pos (by decide) (by decide) (by rw [len]; exact short) (by decide) (wf.store 0) (wf.tstore 0) (wf.rich 0)
  have reply : (h.answer ρ).reply s.vars = h.data.den ρ := ite_eq_left rfl
  generalize h.answer ρ = σ at *
  have links := agree.links scope at_.links
  have here := agree.at_ scope at_
  have path' := agree.holds scope path
  have scope_ := scope
  simp only [Sym.within,Bool.and_eq_true,decide_eq_true_eq] at scope_
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨stack,mem⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := scope_
  have stack := stack.2
  rw [st] at stack
  have rest : o.rest.all (W.within s.vars) = true := by
    refine List.all_eq_true.mpr fun w m => List.all_eq_true.mp stack _ ?_
    unfold Operands.stack; split <;> simp [m]
  have inside (w : W) (m : w ∈ o.stack) : w.den σ = w.den ρ := agree.den (List.all_eq_true.mp stack w m)
  have out := inside o.out (by unfold Operands.stack; split <;> simp)
  have off := inside o.off (by unfold Operands.stack; split <;> simp)
  have size : (h.message σ).memorySize p.cpu.memory = (h.message ρ).memorySize p.cpu.memory := by
    unfold Message.memorySize message; rw [off,out]
  have same : h.data.den σ = h.data.den ρ := by
    rw [h.sent_den here wf' path',h.sent_den at_ wf path,size,off]
  have echo : h.echo p ρ = ⟨(ticket p (h.message ρ)).suspended.journal,.returned (h.data.den ρ),
      (ticket p (h.message ρ)).child.gas - (15 + 3*words h.n),[]⟩ := ite_eq_right rich
  rw [echo]
  have is_ := (h.spans here wf' path').1
  rw [size,out,same] at is_
  refine ⟨agree,wf',Eq.mpr (congrArg (Sym.holds σ) h.after) path',
    Eq.mpr (congrArg (fun u => At σ u _) h.after) ⟨?_,congrArg (·+1) at_.pc,?_,is_,reply.symm,?_⟩⟩
  · rw [agree.frame]; exact regas at_.env _
  · change 1 :: o.rest.map (W.den ρ) = W.den σ (.lit 1) :: o.rest.map (W.den σ)
    rw [W.den,agree.words rest]; rfl
  · obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := links
    refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,fun x m n => ?_⟩
    obtain ⟨w,c⟩ := h13 x m n
    exact ⟨(Bool.or_eq_true ..).mpr (.inr w),c⟩

/-- It gets all but the 64th part. -/
theorem forwards (all : p.env.gas ≤ o.gas.den ρ) : forwarded (p.env.gas - overhead p (h.message ρ)) (h.message ρ).requested =
    (p.env.gas - overhead p (h.message ρ)) - (p.env.gas - overhead p (h.message ρ))/64 :=
  forwarded_all (Nat.le_trans (Nat.sub_le _ _) all)

/-- With less nothing happens, and at most 1 gas is left for the next instruction. -/
theorem fails (all : p.env.gas ≤ o.gas.den ρ) (rich : (ticket p (h.message ρ)).child.gas < 15 + 3*words h.n) :
    (finishCall (ticket p (h.message ρ)) (h.echo p ρ)).env.gas ≤ 1 ∧
    (finishCall (ticket p (h.message ρ)) (h.echo p ρ)).cpu.pc = p.cpu.pc+1 ∧
    image (finishCall (ticket p (h.message ρ)) (h.echo p ρ)) = image p ∧
    p.env.gas ≤ overhead p (h.message ρ) + 15 + 3*words h.n ∧ (h.echo p ρ).gasLeft = 0 := by
  have echo : h.echo p ρ = ⟨(ticket p (h.message ρ)).suspended.journal,.exception,0,[]⟩ := ite_eq_left rich
  have gas : (ticket p (h.message ρ)).child.gas = (p.env.gas - overhead p (h.message ρ)) -
      (p.env.gas - overhead p (h.message ρ))/64 := by
    change forwarded _ _ + stipend _ = _
    unfold stipend; rw [h.transfer,h.forwards all]; rfl
  have few : words h.n ≤ 37 := by have := h.small; unfold echoed at this; unfold words; omega
  rw [gas] at rich
  rw [echo]
  refine ⟨?_,rfl,rfl,by omega,rfl⟩
  change (p.env.gas - overhead p (h.message ρ)) - forwarded (p.env.gas - overhead p (h.message ρ)) (h.message ρ).requested + 0 ≤ 1
  rw [h.forwards all]
  omega

end Echoed

end Hence.Core.Exec
