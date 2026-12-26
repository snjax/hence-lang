import Hence.Core.Exec.Run
import Hence.Core.Sound.Warm

/-! CREATE on the machine, seen from the contract that creates.

The initcode belongs to a package of the family, so its constructor stays on the interpreter that
CREATE has. It may still fail for any reason: too little gas, too little ether or a taken address.
In all cases the account of the creator is as before, except for its nonce and its ether. -/
namespace Hence.Core.Exec
open EVM World World.Execution
open Sound (Creates remaining)
open Open (Sized)
set_option maxRecDepth 4000

/-! ### The constructor -/

/-- The initcode never leaves the interpreter of CREATE, whatever follows it, whoever creates it
and in whatever world. -/
def Quiet (init : EVM.Bytes) : Prop :=
  ∀ [Hash] (tail : EVM.Bytes) (value gas : Nat) (caller self : Address) (s : EVM.Storage.State),
    (init ++ tail).length ≤ 49152 → value < modulus → gas < 2^64 → s.current = (fun _ => 0) →
    (EVM.Storage.run (init ++ tail) ⟨[],value⟩ {caller := caller.val, self := self.val} gas s).1 ≠ .unsupported

/-- Checked by computation, once for each created package. -/
theorem Quiet.of_check {init : EVM.Bytes} {n : Nat} (ok : isolated (Code.ofBytes init) n (initRoute init.length).start = true) : Quiet init := by
  intro H tail value gas caller self s size paid small fresh
  let a : Accounts := {current := fun _ => s.current, logs := s.logs, refund := s.refund}
  let j : State := {ledger := {state := a, code := fun _ => init ++ tail, balance := fun _ => value}, warmSlot := fun _ => s.warm}
  let f : World.Frame := ⟨self,self,caller,value,[],gas,false⟩
  have wf : (entryVal (Storage.hashed j (start j f)) j f).WF := by
    refine ⟨small,paid,Nat.le_refl _,fun b => ?_,Nat.two_pow_pos 64,fun _ => Nat.two_pow_pos 64,fun _ => Nat.two_pow_pos 256,fun _ k _ => ?_,fun _ k _ => Nat.two_pow_pos 256,
      fun _ => paid⟩
    · cases b with
      | code => exact Nat.lt_of_le_of_lt size (by decide)
      | data | reply => exact Nat.two_pow_pos 256
    · change s.current k < _
      rw [fresh]; exact Nat.two_pow_pos 256
  exact isolated_sound (p := start j f) j rfl ok wf (initRoute_holds (init := init) (tail := tail) rfl size) (Nat.succ_pos 0) (Code.ofBytes_for init tail)
    (entry_rep _).toAt (fun _ m => m) _ _ (Nat.lt_succ_self _)

/-! ### The creator -/

variable [H : Hash] {p q : Process}

/-- What the creator finds after the instruction. `left` is its gas after the price of CREATE. -/
structure Crafts (p q : Process) (left off size : Nat) (rest : List Nat) (w : Nat) : Prop where
  small : w < 2^160
  cpu : q.cpu = ⟨p.cpu.pc+1,w :: rest,EVM.Storage.extend p.cpu.memory off size⟩
  env : q.env = {p.env with gas := q.env.gas}
  gas : q.env.gas ≤ left
  size : q.returnData.length < 2^64
  calm : Calm p.env.owner [] p.journal q.journal

omit H in
private theorem calm_attempt (j : State) (me addr : Address) : Calm me [] j (LocalCreate.attempt j me addr) :=
  ⟨rfl,fun _ => rfl,fun h => absurd rfl h,rfl,rfl,rfl,fun _ h => h⟩

omit H in
private theorem calm_install {j : State} {me addr : Address} (other : me ≠ addr) (value : Nat) (code : EVM.Bytes)
    (post : EVM.Storage.State) : Calm me [] j (LocalCreate.install j me addr value code post) := by
  have t : (j.ledger.transfer me addr value).state = j.ledger.state ∧
      (j.ledger.transfer me addr value).code = j.ledger.code := by
    unfold World.Calls.Ledger.transfer; split <;> exact ⟨rfl,rfl⟩
  refine ⟨?_,fun _ => ?_,fun h => absurd rfl h,?_,?_,rfl,fun x h => ?_⟩
  · change (if me = addr then code else (j.ledger.transfer me addr value).code me) = _
    rw [ite_eq_right other,t.2]
  · change (if me = addr then post.current else (j.ledger.transfer me addr value).state.current me) = _
    rw [ite_eq_right other,t.1]
  · change (j.ledger.transfer me addr value).state.transient me = _
    rw [t.1]
  · change (j.ledger.transfer me addr value).state.timestamp = _
    rw [t.1]
  · change (if me = addr then post.warm else j.warmSlot me) x = true
    rw [ite_eq_right other]; exact h

omit H in
theorem Calm.trans {me : Address} {j k l : Journal} (a : Calm me [] j k) (b : Calm me [] k l) : Calm me [] j l :=
  ⟨b.code.trans a.code,fun _ => (b.store rfl).trans (a.store rfl),fun h => absurd rfl h,b.brief.trans a.brief,b.time.trans a.time,b.depth.trans a.depth,
    fun x h => b.warm x (a.warm x h)⟩

/-- A creation either cannot be paid for, or the creator goes on. -/
theorem create_crafts {init tail : EVM.Bytes} {value off size : Nat} {rest : List Nat} (quiet : Quiet init)
    (code : EVM.slice p.cpu.memory off size = init ++ tail) (ro : p.env.readOnly = false) (small : size ≤ 49152)
    (rich : p.env.gas < 2^64) (paid : value < modulus) (solid : p.journal.ledger.code p.env.owner ≠ []) :
    (p.env.gas < LocalCreate.cost p.cpu.memory off size ∧
      LocalCreate.create p value off size rest = .halt .exception 0) ∨
    (LocalCreate.cost p.cpu.memory off size ≤ p.env.gas ∧ ∃ q w, LocalCreate.create p value off size rest = .next q ∧
      Crafts p q (p.env.gas - LocalCreate.cost p.cpu.memory off size) off size rest w) := by
  by_cases low : p.env.gas < LocalCreate.cost p.cpu.memory off size
  · exact .inl ⟨low,by unfold LocalCreate.create; dsimp only; rw [ite_eq_left (.inr (.inr low))]⟩
  refine .inr ⟨Nat.le_of_not_lt low,?_⟩
  unfold LocalCreate.create
  dsimp only
  rw [ite_eq_right (by rw [ro]; simp; omega)]
  generalize left_ : p.env.gas - LocalCreate.cost p.cpu.memory off size = left
  have less : left < 2^64 := by omega
  split
  · exact ⟨_,0,rfl,Nat.two_pow_pos 160,rfl,rfl,by change left - (left - left/64) + (left - left/64) ≤ left; omega,
      Nat.two_pow_pos 64,⟨rfl,fun _ => rfl,fun h => absurd rfl h,rfl,rfl,rfl,fun _ h => h⟩⟩
  split
  · exact ⟨_,0,rfl,Nat.two_pow_pos 160,rfl,rfl,by change left - (left - left/64) + 0 ≤ left; omega,
      Nat.two_pow_pos 64,calm_attempt ..⟩
  next free =>
  have other : p.env.owner ≠ Create.address p.env.owner (p.journal.ledger.nonce p.env.owner) := by
    intro e
    rw [← e] at free
    exact free (.inr solid)
  rw [code]
  have runs := quiet tail value (left - left/64) p.env.owner
    (Create.address p.env.owner (p.journal.ledger.nonce p.env.owner))
    {warm := p.journal.warmSlot (Create.address p.env.owner (p.journal.ledger.nonce p.env.owner)),
      logs := p.journal.ledger.state.logs, refund := p.journal.ledger.state.refund}
    (by rw [← code,slice_length]; exact small) paid (by omega) rfl
  generalize ran : EVM.Storage.run (init ++ tail) _ _ _ _ = out at runs ⊢
  have metered : remaining out ≤ left - left/64 := ran ▸ Open.run_metered
  obtain ⟨result,post⟩ := out
  unfold LocalCreate.finish
  cases result with
  | unsupported => exact absurd rfl runs
  | exception =>
    exact ⟨_,0,rfl,Nat.two_pow_pos 160,rfl,rfl,by change left - (left - left/64) + 0 ≤ left; omega,
      Nat.two_pow_pos 64,calm_attempt ..⟩
  | done r d back =>
    have metered : back ≤ left - left/64 := metered
    cases r with
    | true =>
      exact ⟨_,0,rfl,Nat.two_pow_pos 160,rfl,rfl,by change left - (left - left/64) + back ≤ left; omega,
        Open.run_short (by omega) ran,calm_attempt ..⟩
    | false =>
      dsimp only
      split
      · exact ⟨_,_,rfl,Fin.isLt _,rfl,rfl,
          by change left - (left - left/64) + (back - Deployment.deposit d) ≤ left; omega,
          Nat.two_pow_pos 64,(calm_attempt ..).trans (calm_install other ..)⟩
      · exact ⟨_,0,rfl,Nat.two_pow_pos 160,rfl,rfl,by change left - (left - left/64) + 0 ≤ left; omega,
          Nat.two_pow_pos 64,calm_attempt ..⟩

/-! ### The executor -/

variable {ρ : Val} {s t : Sym} {c : Code} {o : Outside} {i n : W}

/-- The valuation after a creation. -/
def Crafted.answer (ρ : Val) (s : Sym) (q : Process) (w : Nat) : Val := ρ.hears s.vars q.journal w 0 q.returnData []

theorem Crafted.returns (h : Crafted c o s i n) {v : W} {r : List W} (at_ : At ρ s p) (wf : ρ.WF) (path : s.holds ρ)
    (pos : 0 < s.vars) (st : s.stack = v :: i :: n :: r) (scope : s.within s.vars = true)
    (own : ρ.frame.codeAt = ρ.frame.owner) {left w : Nat}
    (done : Crafts p q left h.off h.size (r.map (W.den ρ)) w) (rich : q.journal.ledger.balance ρ.frame.owner < modulus) :
    Agree s.vars ρ (Crafted.answer ρ s q w) ∧ (Crafted.answer ρ s q w).WF ∧
      (h.after v r).holds (Crafted.answer ρ s q w) ∧ At (Crafted.answer ρ s q w) (h.after v r) q := by
  have calm : Calm ρ.frame.owner [] p.journal q.journal := at_.owner ▸ done.calm
  generalize e : Crafted.answer ρ s q w = σ
  have agree : Agree s.vars ρ σ := e ▸ Val.hears_agree pos
  have links := agree.links scope at_.links
  have scope_ := scope
  simp only [Sym.within,Bool.and_eq_true,decide_eq_true_eq] at scope_
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨stack,mem⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := scope_
  have stack := stack.2
  rw [st] at stack
  have rest : r.all (W.within s.vars) = true :=
    List.all_eq_true.mpr fun w m => List.all_eq_true.mp stack _ (by simp [m])
  have word : σ.var s.vars = w := by rw [← e]; exact ite_eq_left rfl
  have reply : σ.reply s.vars = q.returnData := by rw [← e]; exact ite_eq_left rfl
  have world : σ.world s.vars = q.journal := by rw [← e]; exact ite_eq_left rfl
  have frame : σ.frame = ρ.frame := agree.frame
  refine ⟨agree,?_,?_,?_⟩
  · rw [← e]
    refine wf.hears pos (Nat.lt_trans done.small (by decide)) (by decide) done.size (by decide) ?_ ?_ rich
    · rw [calm.store rfl,at_.links.store]; exact over_lt wf (wf.store s.epoch) _
    · rw [calm.brief,at_.links.tstore]; exact over_lt wf (wf.tstore s.epoch) _
  · intro f m
    rcases List.mem_cons.mp m with rfl | m
    · change Bin.eval .lt (W.den σ (.var s.vars)) (W.den σ (.lit (2^160))) ≠ 0
      rw [W.den,W.den,word,Nat.mod_eq_of_lt (show 2^160 < modulus by decide)]
      change flag (w < 2^160) ≠ 0
      rw [flag,ite_eq_left done.small]; decide
    · exact agree.holds scope path f m
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [frame,done.env]
      exact regas at_.env _
    · rw [done.cpu]; exact congrArg (·+1) at_.pc
    · rw [done.cpu]
      change w :: r.map (W.den ρ) = W.den σ (.var s.vars) :: r.map (W.den σ)
      rw [W.den,word,agree.words rest]
    · rw [done.cpu]
      change Lay σ (s.mem.extend h.off h.size) s.high s.loose (EVM.Storage.extend p.cpu.memory h.off h.size)
      rw [(Sym.flat_eq h.flat).1,(Sym.flat_eq h.flat).2]
      refine Lay.of ?_
      rw [Mem.extend_den,agree.mem mem,← at_.flat_mem h.flat]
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
      · rw [frame,calm.store rfl,← frame,links.store]; rfl
      · rw [frame,calm.brief,← frame,links.tstore]; rfl
      · change _ = (σ.world s.vars).ledger.state.logs ++ []
        rw [world,List.append_nil]
      · intro k m
        rw [frame]
        exact calm.warm _ (by rw [← frame]; exact links.warm k m)
      · exact links.asks
      · intro x m none_
        cases m
        cases none_

end Hence.Core.Exec
