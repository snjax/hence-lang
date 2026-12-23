import Hence.Core.Sound.Takeover
import Hence.Core.Sound.Leaving

/-! Every call into a contract with two versions, in every stage. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage

variable [H : Hash] {C : Succession} {asked : List Bytes} {me x : Address} {j k : State} {f : Frame} {a : Outcome}
  {s : Spec.State}

omit H in
theorem _root_.Hence.Core.Succession.Checked.solid (h : C.Checked) : C.code ≠ [] := h.base.solid

omit H in
theorem _root_.Hence.Core.Succession.Checked.solid' (h : C.Checked) : C.new.runtime ≠ [] := by
  intro e
  have := h.alone
  simp [Package.solitary,e] at this

theorem _root_.Hence.Core.Succession.Checked.rests (h : C.Checked) {s : Succession.Stage} (at_ : C.At asked me j s)
    (r : Rests me j k) : C.At asked me k s := by
  have time : blockTime k = blockTime j := by
    obtain ⟨v,e⟩ := r.account
    exact congrArg Account.time e
  cases s with
  | first s =>
    obtain ⟨code,tick,at_⟩ := at_
    exact ⟨(r.code me (by rw [code]; exact h.solid)).trans code,by rw [time]; exact tick,at_rests at_ (account_rests r)⟩
  | second x s =>
    obtain ⟨code,tick,there,native,seat,at_⟩ := at_
    exact ⟨(r.code me (by rw [code]; exact h.solid)).trans code,by rw [time]; exact tick,
      (r.code x (by rw [there]; exact h.solid')).trans there,native,seat,at_rests at_ (account_rests r)⟩
  | astray x c =>
    have code : j.ledger.code me = C.code := at_
    exact (r.code me (by rw [code]; exact h.solid)).trans code

/-- A call while the second version runs. -/
theorem _root_.Hence.Core.Succession.Checked.second (h : C.Checked) (own : Own me f) (sane : Sane j f)
    (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H C.old.layout.fieldBits asked)
    (ran : run j f = some a) (at_ : C.At asked me j (.second x s)) :
    ∃ t, C.At asked me a.pending t ∧ C.Later me (blockTime j) (.second x s) t ∧ C.Does asked j f a (.second x s) t := by
  obtain ⟨code,tick,there,native',seat,at_⟩ := at_
  have native : precompile me = false := own.2 ▸ run_native ran
  have word : seatOf j me = Spec.seated (C.upgrade.number+1) x.val := by
    rw [← seat,← seats_word h.seatAfter at_.phase.2.1]; rfl
  have later : C.upgrade.number < seatOf j me >>> 160 := by rw [word,seated_shift x.isLt]; exact Nat.lt_succ_self _
  have here : seated j me = x := by unfold seated; rw [word]; exact seated_address x
  have stay (p : C.new.Passes asked j f s a s) (back : a.pending = j) :
      ∃ t, C.At asked me a.pending t ∧ C.Later me (blockTime j) (.second x s) t ∧ C.Does asked j f a (.second x s) t :=
    ⟨.second x s,by rw [back]; exact ⟨code,tick,there,native',seat,at_⟩,.second (.refl _ _),.second p⟩
  have bits : ¬ Collides H C.new.layout.fieldBits asked := by
    rw [placed_bits h.after,placed_bits h.before]; exact safe
  have full := forwarded h.base.fronts.real own native code later
  rw [here] at full
  obtain ⟨a',ran',relay⟩ := full.resolve_right fun lost => by have := lost.run; rw [ran] at this; cases this
  obtain rfl : a' = a := Option.some.inj (ran'.symm.trans ran)
  -- The second version has answered.
  have answered {G : Nat} {b : Outcome} (paid : f.gas ≤ G + (moving f.data.length + 2156) + 2600)
      (child : run (lentWorld (glance j me seatSlot) x) (relayed f x f.data G) = some b)
      (asks : ∀ h ∈ hashed (lentWorld (glance j me seatSlot) x) (start (lentWorld (glance j me seatSlot) x)
        (relayed f x f.data G)),h ∈ hashed j (start j f))
      (fine : Sane j f → Sane (lentWorld (glance j me seatSlot) x) (relayed f x f.data G))
      (ends : (a'.exit = passed b.exit.success (returned (glance j me seatSlot) x b) (World.Calls.data b.exit) ∧
          a'.pending = if a'.exit.success then returned (glance j me seatSlot) x b else j) ∨
        (G/64 + b.gasLeft < moving (World.Calls.data b.exit).length + 32 ∧ a'.exit = .exception ∧ a'.pending = j)) :
      ∃ t, C.At asked me a'.pending t ∧ C.Later me (blockTime j) (.second x s) t ∧ C.Does asked j f a' (.second x s) t := by
    have mine : (lentWorld (glance j me seatSlot) x).ledger = j.ledger := rfl
    obtain ⟨b',t,ran₂,_,_,meets,ready⟩ := guest (me := me) (j := lentWorld (glance j me seatSlot) x)
      (f := relayed f x f.data G) (sel := fun _ => True) h.alone (serves_all h.next) trivial own.1 rfl native native' (fine sane) (by rw [mine]; exact there) tick.2.1
      (by rw [account_ledger mine]; exact at_) (fun b m => known b (asks b m)) bits
    obtain rfl : b' = b := Option.some.inj (ran₂.symm.trans child)
    have codes := run_code child
    have meets := meets_real (f := {relayed f x f.data G with codeAt := me}) own.1 (j := lentWorld (glance j me seatSlot) x)
      (R := C.code) code ((congrFun codes me).trans code) meets
    rcases passes (j := j) (K := glance j me seatSlot) own.1 rfl meets paid ends with ⟨p,back⟩ | ⟨p,back,ok⟩
    · exact stay p back
    · have world : a'.pending.ledger = b'.pending.ledger := by rw [back]; unfold returned; rw [ok]; rfl
      have time : blockTime a'.pending = blockTime j := ran_time ran
      refine ⟨.second x t,⟨?_,by rw [time]; exact tick,?_,native',?_,?_⟩,.second (passes_moves own.1 sane p),.second p⟩
      · rw [run_code ran]; exact code
      · rw [run_code ran]; exact there
      · rw [passes_still h.still p]; exact seat
      · rw [account_ledger world]; exact at_of_ready h.free ready
  cases relay with
  | short low out =>
    refine stay (.short ?_ (by rw [out]; rfl) (by rw [out])) (by rw [out])
    unfold passNeed
    omega
  | deep full fail back => exact stay (.deep full fail back) back
  | called G b paid child asks fine _ exit left => exact answered paid child asks fine (.inl ⟨exit,left⟩)
  | late G b paid child asks fine _ low exit back => exact answered paid child asks fine (.inr ⟨low,exit,back⟩)

omit H in
theorem leaving_seat : C.leaving s x Spec.seat [] = Spec.seated C.upgrade.number x.val := seat_written

omit H in
private theorem next_number {b n x : Nat} {s : Spec.State} (pos : 0 < b) (small : x < b) (at_ : s Spec.seat [] = n*b + x) :
    ((Spec.Expr.op .add (.lit ((n+1)*b)) (.op .mod Spec.held (.lit b))).eval s Spec.nobody []).getD 0 = (n+1)*b + x := by
  simp only [Spec.held,Spec.Expr.eval,Spec.evalAll,Spec.Op.apply,Option.bind_eq_bind,Option.bind_some,Option.pure_def,at_]
  rw [ite_eq_right (Nat.ne_of_gt pos)]
  simp only [Option.bind_some,Option.getD_some]
  rw [Nat.mul_comm n,Nat.mul_add_mod,Nat.mod_eq_of_lt small]

omit H in
/-- The second version finds its own number at the seat. -/
theorem heritage_seat (h : C.Checked) : C.heritage s x Spec.seat [] = Spec.seated (C.upgrade.number+1) x.val := by
  have seated := h.seated
  have at_ := leaving_seat (C := C) (s := s) (x := x)
  have all (e : Spec.Expr) (at_ : C.upgrade.fields.lookup Spec.seat = some (.value e)) :
      C.heritage s x Spec.seat [] = (e.eval (C.leaving s x) Spec.nobody []).getD 0 := by
    unfold Succession.heritage Spec.Upgrade.state
    rw [at_]
    exact ite_eq_left rfl
  rw [all _ seated]
  exact next_number (Nat.two_pow_pos 160) x.isLt at_

omit H in
private theorem need_short {gas c m k : Nat} (low : gas < c + 39 + 2600) : gas < c + 2639 + max (m + m/63 + 1) k := by omega

omit H in
private theorem need_late {gas c m k G l : Nat} (paid : gas ≤ G + (c + 39) + 2600) (low : G/64 + l < k) :
    gas < c + 2639 + max (m + m/63 + 1) (64*k) := by omega

omit H in
private theorem need_child {gas c m k G : Nat} (paid : gas ≤ G + (c + 39) + 2600) (low : G - G/64 < m) :
    gas < c + 2639 + max (m + m/63 + 1) k := by omega

/-- `Replaceable.Checked.opening` for the first of two versions. -/
theorem _root_.Hence.Core.Succession.Checked.opening (h : C.Checked) (own : Own me f) (native : precompile me = false)
    (sane : Sane j f) (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H C.old.layout.fieldBits asked)
    (at_ : C.At asked me j (.first s)) :
    (∃ a t, run j f = some a ∧ C.old.Meets asked j f s a t ∧ (Selects f.data C.sig → a.exit.success = false) ∧
      C.old.At asked (account me (install me C.old.runtime a.pending)) (.idle t)) ∨
    ∃ (q : Process) (x : Address), Steps (start j f) q ∧ q.cpu.pc = 59 ∧ q.cpu.stack.length ≤ 1000 ∧ f.gas ≤ q.env.gas + C.cost ∧
      Selects f.data C.sig ∧ Abi.input C.old.spec f.data = .method C.sig [x.val] ∧ nextWord f.data = x.val ∧
      36 ≤ f.data.length ∧ C.upgrade.gate.Allows s (ctx j f) ∧ q.journal.ledger.state.logs = j.ledger.state.logs ∧
      _root_.Hence.Core.Kept f.owner (install me C.old.runtime j) (install me C.old.runtime q.journal) ∧
      C.old.At asked (account me (install me C.old.runtime q.journal)) (.idle (C.leaving s x)) :=
  h.base.opening own native sane known safe ⟨at_.1,at_.2.1.1,at_.2.2⟩

/-- The second version always answers when the first one hands over to it. -/
private theorem taken (h : C.Checked) (own : Own me f) (native : precompile me = false) (sane : Sane j f)
    (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H C.old.layout.fieldBits asked)
    (code : j.ledger.code me = C.code) (tick : C.Ticks (blockTime j)) {q : Process} (go : Steps (start j f) q)
    (chosen : Selects f.data C.sig) (word : nextWord f.data = x.val) (long : 36 ≤ f.data.length)
    (allowed : C.upgrade.gate.Allows s (ctx j f))
    (kept : _root_.Hence.Core.Kept f.owner (install me C.old.runtime j) (install me C.old.runtime q.journal))
    (mine : C.old.At asked (account me (install me C.old.runtime (lentWorld q.journal x))) (.idle (C.leaving s x)))
    {G : Nat} (good : j.ledger.code x = C.new.runtime) (native' : precompile x = false)
    (asks : ∀ h ∈ hashed (lentWorld q.journal x) (start (lentWorld q.journal x) (relayed f x (handed f.data) G)),
      h ∈ hashed j (start j f))
    (fine : Sane j f → Sane (lentWorld q.journal x) (relayed f x (handed f.data) G)) :
    ∃ b, run (lentWorld q.journal x) (relayed f x (handed f.data) G) = some b ∧ World.Calls.data b.exit = [] ∧
      ((b.exit.success = false ∧ (G - G/64 < (C.mover.gas.lookup C.sig).getD 0 ∨ f.readOnly = true)) ∨
        b.exit.success = true ∧ C.new.At asked (account me (install me C.new.runtime b.pending)) (.idle (C.heritage s x)) ∧
          b.pending.ledger.state.logs = q.journal.ledger.state.logs ∧
          _root_.Hence.Core.Kept me (lentWorld q.journal x) b.pending) := by
  have codeK : q.journal.ledger.code = j.ledger.code := go.code
  have clock : blockTime (lentWorld q.journal x) = blockTime j := congrArg Fin.val kept.time
  have inputs : (C.upgrade.mover C.keep).inputs = [{name := "next", ty := .address, wire := .address}] := rfl
  have ⟨sel,read_,target⟩ := handed_input (p := C.mover.spec) (by rw [h.move]; rfl) h.name inputs chosen long
  rw [word] at read_
  have price : C.mover.claim (handed f.data) = (C.mover.gas.lookup C.sig).getD 0 := by
    unfold Package.claim; rw [target]; dsimp only; rw [h.name]
  have := h.takes (f := relayed f x (handed f.data) G) own.1 rfl native native' (fine sane)
    ((congrFun codeK me).trans code) ((congrFun codeK x).trans good) (by rw [clock]; exact tick) mine leaving_seat read_ sel
    allowed.2 (fun b m => known b (asks b m)) safe
  rw [show (relayed f x (handed f.data) G).data = handed f.data from rfl,price] at this
  exact this

/-- A call while the first version runs. -/
theorem _root_.Hence.Core.Succession.Checked.first (h : C.Checked) (own : Own me f) (sane : Sane j f)
    (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H C.old.layout.fieldBits asked)
    (ran : run j f = some a) (at_ : C.At asked me j (.first s)) :
    ∃ t, C.At asked me a.pending t ∧ C.Later me (blockTime j) (.first s) t ∧ C.Does asked j f a (.first s) t := by
  have native : precompile me = false := own.2 ▸ run_native ran
  have time : blockTime a.pending = blockTime j := ran_time ran
  have codes : a.pending.ledger.code = j.ledger.code := run_code ran
  have ⟨code,tick,_⟩ := at_
  rcases h.opening own native sane known safe at_ with ⟨a',t,ran',meets,honest,after⟩ |
    ⟨q,x,go,pc,stack,paid,chosen,input,word,long,allowed,logs,kept,mine⟩
  · obtain rfl : a' = a := Option.some.inj (ran'.symm.trans ran)
    exact ⟨.first t,⟨(congrFun codes me).trans code,by rw [time]; exact tick,after⟩,
      .first (meets_moves own.1 sane meets),.first meets honest⟩
  have undone (fail : a.exit.success = false) (back : a.pending = j)
      (why : f.gas < C.need ∨ 1024 ≤ j.depth ∨ f.readOnly = true ∨ j.ledger.code x ≠ C.new.runtime) :
      ∃ t, C.At asked me a.pending t ∧ C.Later me (blockTime j) (.first s) t ∧ C.Does asked j f a (.first s) t :=
    ⟨.first s,by rw [back]; exact at_,.first (.refl _ _),.undone x input allowed fail back why⟩
  have depth : q.journal.depth = j.depth := go.depth
  have codeK : q.journal.ledger.code = j.ledger.code := go.code
  have next : (Fin.ofNat (2^160) (nextWord f.data) : Address) = x := by
    rw [word]; exact Fin.ext (Nat.mod_eq_of_lt x.isLt)
  have full := handed_over h.base.fronts.real own native code go pc stack paid
  rw [next] at full
  obtain ⟨a',ran',relay⟩ := full.resolve_right fun lost => by have := lost.run; rw [ran] at this; cases this
  obtain rfl : a' = a := Option.some.inj (ran'.symm.trans ran)
  rw [← account_ledger (k := lentWorld q.journal x) (j := q.journal) rfl] at mine
  have took {G : Nat} {b : Outcome} (good : j.ledger.code x = C.new.runtime)
      (child : run (lentWorld q.journal x) (relayed f x (handed f.data) G) = some b) asks fine :=
    have ⟨b',ran₂,rest⟩ := taken h own native sane known safe code tick go chosen word long allowed kept mine good
      (run_native child) asks fine
    (Option.some.inj (ran₂.symm.trans child) ▸ rest :
      World.Calls.data b.exit = [] ∧
      ((b.exit.success = false ∧ (G - G/64 < (C.mover.gas.lookup C.sig).getD 0 ∨ f.readOnly = true)) ∨
        b.exit.success = true ∧ C.new.At asked (account me (install me C.new.runtime b.pending)) (.idle (C.heritage s x)) ∧
          b.pending.ledger.state.logs = q.journal.ledger.state.logs ∧
          _root_.Hence.Core.Kept me (lentWorld q.journal x) b.pending))
  cases relay with
  | short low out => exact undone (by rw [out]; rfl) (by rw [out]) (.inl (need_short low))
  | deep full fail back => exact undone fail back (.inr (.inl (depth ▸ full)))
  | late G b paid child asks fine _ low exit back =>
    refine undone (by rw [exit]; rfl) back ?_
    by_cases good : j.ledger.code x = C.new.runtime
    · have := (took good child asks fine).1
      rw [this] at low
      exact .inl (need_late paid low)
    · exact .inr (.inr (.inr good))
  | called G b paid child asks fine _ exit left =>
    have failed (no : a'.exit.success = false) : a'.pending = j := by rw [left,no]; rfl
    by_cases good : j.ledger.code x = C.new.runtime
    · obtain ⟨none_,⟨bad,why⟩ | ⟨ok,now,logs',kept'⟩⟩ := took good child asks fine
      · have no : a'.exit.success = false := by rw [exit,bad]; rfl
        refine undone no (failed no) ?_
        rcases why with low | ro
        · exact .inl (need_child paid low)
        · exact .inr (.inr (.inl ro))
      · have back : (returned q.journal x b).ledger = b.pending.ledger := by unfold returned; rw [ok]; rfl
        have seat : seatOf (returned q.journal x b) me = Spec.seated (C.upgrade.number+1) x.val := by
          have := seats_word h.seatAfter now.phase.2.1
          rw [← heritage_seat (s := s) h]
          refine Eq.trans ?_ this
          change (returned q.journal x b).ledger.state.current me seatSlot = _
          rw [back]; rfl
        have exit : a'.exit = .returned [] := by
          rw [exit,ok]
          exact ite_eq_left ⟨rfl,by rw [seat,seated_shift x.isLt]; exact Nat.lt_succ_self _⟩
        have world : a'.pending.ledger = b.pending.ledger := by rw [left,exit]; exact back
        have codeB := run_code child
        refine ⟨.second x (C.heritage s x),⟨(congrFun codes me).trans code,by rw [time]; exact tick,
          (congrFun codes x).trans good,run_native child,heritage_seat h,by rw [account_ledger world]; exact now⟩,
          .upgrade (.refl _ _) (genuine own.1 sane) allowed (.refl _ _),.upgrade x input allowed exit ?_ ?_⟩
        · refine ⟨codes,?_,?_,?_,?_,?_⟩ <;> rw [world]
          · exact kept'.balance.trans kept.balance
          · exact kept'.nonce.trans kept.nonce
          · exact kept'.time.trans kept.time
          · intro y ne
            have one := kept'.others y (own.1 ▸ ne)
            have two := kept.others y ne
            exact ⟨one.1.trans two.1,one.2.trans two.2⟩
          · rw [own.1]
            exact kept'.transient.trans (own.1 ▸ kept.transient)
        · rw [world]
          exact logs'.trans logs
    · cases ok : a'.exit.success with
      | false => exact undone ok (failed ok) (.inr (.inr (.inr good)))
      | true =>
        have some_ : j.ledger.code x ≠ [] := by
          intro empty
          rw [exit,nobody (B := C.base) h.base.fronts mine ((congrFun codeK x).trans empty) child] at ok
          cases ok
        exact ⟨.astray x (j.ledger.code x),(congrFun codes me).trans code,
          .leave (.refl _ _) (genuine own.1 sane) allowed some_ good,.leave x input allowed some_ good⟩

/-- An own call without an end has named code that is not the second version. Nothing else can keep it waiting. -/
theorem _root_.Hence.Core.Succession.Checked.waits (h : C.Checked) (own : Own me f) (native : precompile me = false)
    (sane : Sane j f) (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H C.old.layout.fieldBits asked)
    (at_ : C.At asked me j (.first s)) (none_ : run j f = none) :
    LocalCreate.run j f = none ∧ ∃ x : Address, Abi.input C.old.spec f.data = .method C.sig [x.val] ∧
      C.upgrade.gate.Allows s (ctx j f) ∧ (j.ledger.code x = C.new.runtime → precompile x = true) := by
  have ⟨code,tick,_⟩ := at_
  rcases h.opening own native sane known safe at_ with ⟨a,_,ran,_⟩ |
    ⟨q,x,go,pc,stack,paid,chosen,input,word,long,allowed,_,kept,mine⟩
  · rw [ran] at none_; cases none_
  have next : (Fin.ofNat (2^160) (nextWord f.data) : Address) = x := by
    rw [word]; exact Fin.ext (Nat.mod_eq_of_lt x.isLt)
  have full := handed_over h.base.fronts.real own native code go pc stack paid
  rw [next] at full
  have lost := full.resolve_left fun ⟨_,ran,_⟩ => by rw [ran] at none_; cases none_
  refine ⟨lost.top,x,input,allowed,fun good => ?_⟩
  cases native' : precompile x with
  | true => rfl
  | false =>
    obtain ⟨G,child,fine,asks⟩ := lost.child
    rw [← account_ledger (k := lentWorld q.journal x) (j := q.journal) rfl] at mine
    obtain ⟨_,ran,_⟩ := taken h own native sane known safe code tick go chosen word long allowed kept mine good native'
      (asks native') fine
    rw [child] at ran; cases ran

/-- The second version always answers. -/
theorem _root_.Hence.Core.Succession.Checked.replies (h : C.Checked) (own : Own me f) (native : precompile me = false)
    (sane : Sane j f) (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H C.old.layout.fieldBits asked)
    (at_ : C.At asked me j (.second x s)) : ∃ a, run j f = some a := by
  obtain ⟨code,tick,there,native',seat,at_⟩ := at_
  have word : seatOf j me = Spec.seated (C.upgrade.number+1) x.val := by
    rw [← seat,← seats_word h.seatAfter at_.phase.2.1]; rfl
  have later : C.upgrade.number < seatOf j me >>> 160 := by rw [word,seated_shift x.isLt]; exact Nat.lt_succ_self _
  have here : seated j me = x := by unfold seated; rw [word]; exact seated_address x
  have full := forwarded h.base.fronts.real own native code later
  rw [here] at full
  rcases full with ⟨a,ran,_⟩ | lost
  · exact ⟨a,ran⟩
  obtain ⟨G,child,fine,asks⟩ := lost.child
  have mine : (lentWorld (glance j me seatSlot) x).ledger = j.ledger := rfl
  obtain ⟨_,_,ran,_⟩ := guest (me := me) (j := lentWorld (glance j me seatSlot) x)
    (f := relayed f x f.data G) (sel := fun _ => True) h.alone (serves_all h.next) trivial own.1 rfl native native'
    (fine sane) (by rw [mine]; exact there) tick.2.1 (by rw [account_ledger mine]; exact at_)
    (fun b m => known b (asks native' b m)) (by rw [placed_bits h.after,placed_bits h.before]; exact safe)
  rw [child] at ran; cases ran

/-- All that has to be shown about the frames of the contract. -/
theorem _root_.Hence.Core.Succession.Checked.staged (h : C.Checked) (safe : ¬ Collides H C.old.layout.fieldBits asked) :
    Staged me asked (C.At asked me) (C.Later me) (C.Does asked) where
  refl := fun _ s => by
    cases s with
    | first => exact .first (.refl _ _)
    | second => exact .second (.refl _ _)
    | astray => exact .astray _ _
  trans := fun a b => by
    cases a with
    | first m => cases b with
      | first n => exact .first (m.trans n)
      | upgrade n r w t => exact .upgrade (m.trans n) r w t
      | leave n r w o p => exact .leave (m.trans n) r w o p
    | upgrade m r w t => cases b with | second n => exact .upgrade m r w (t.trans n)
    | second m => cases b with | second n => exact .second (m.trans n)
    | leave m r w o p => cases b with | astray => exact .leave m r w o p
    | astray => exact b
  rests := h.rests
  solid := fun {j s} at_ => by
    have code : j.ledger.code me = C.code := by
      cases s with
      | first | second => exact at_.1
      | astray => exact at_
    rw [code]; exact h.solid
  frame := fun {j f a s} own sane known ran at_ => by
    cases s with
    | first s => exact h.first own sane known safe ran at_
    | second x s => exact h.second own sane known safe ran at_
    | astray x c =>
      refine ⟨.astray x c,?_,.astray x c,.astray x c⟩
      have codes := run_code ran
      unfold Succession.At at at_ ⊢
      rw [codes]
      exact at_

end Hence.Core.Sound
