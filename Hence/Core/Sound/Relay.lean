import Hence.Core.Sound.Front

/-! A frame that gives its call to other code of the same account.

Both fixed blocks do this: some instructions, one DELEGATECALL, some more
instructions. Here is everything such a frame can come to. Gas is the only
reason to fail that the other code does not give, apart from the depth of the
call stack. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage

/-! ### Prices -/

/-- A price that depends on how many bytes are passed on. -/
structure Fee where
  base : Nat := 0
  copies : Nat := 0
  /-- Copies begin at most here. -/
  reach : Nat := 0
  deriving DecidableEq, Repr, Inhabited

def Fee.den (c : Fee) (n : Nat) : Nat := c.base + c.copies*(3 + 3*EVM.words n + EVM.memCost (c.reach + n))

def Fee.le (a b : Fee) : Bool := decide (a.base ≤ b.base ∧ a.copies ≤ b.copies ∧ a.reach ≤ b.reach)

def Fee.add (c : Fee) (n : Nat) : Fee := {c with base := c.base + n}

def Fee.copy (c : Fee) (dst : Nat) : Fee := {c with copies := c.copies + 1, reach := max c.reach dst}

def Fee.join (a b : Fee) : Fee := ⟨max a.base b.base,max a.copies b.copies,max a.reach b.reach⟩

theorem memCost_mono {a b : Nat} (le : a ≤ b) : EVM.memCost a ≤ EVM.memCost b := by
  have : EVM.words a ≤ EVM.words b := by unfold EVM.words; omega
  unfold EVM.memCost
  exact Nat.add_le_add (Nat.mul_le_mul_left 3 this) (Nat.div_le_div_right (Nat.pow_le_pow_left this 2))

theorem Fee.le_den {a b : Fee} (h : a.le b = true) (n : Nat) : a.den n ≤ b.den n := by
  have ⟨x,y,z⟩ := of_decide_eq_true h
  unfold Fee.den
  have := memCost_mono (Nat.add_le_add_right z n)
  exact Nat.add_le_add x (Nat.mul_le_mul y (by omega))

theorem Fee.add_den (c : Fee) (k n : Nat) : (c.add k).den n = c.den n + k := by unfold Fee.den Fee.add; dsimp only; omega

theorem Fee.copy_den (c : Fee) (dst n : Nat) : c.den n + (3 + 3*EVM.words n + EVM.memCost (dst+n)) ≤ (c.copy dst).den n := by
  unfold Fee.den Fee.copy
  dsimp only
  have a := memCost_mono (Nat.add_le_add_right (Nat.le_max_left c.reach dst) n)
  have b := memCost_mono (Nat.add_le_add_right (Nat.le_max_right c.reach dst) n)
  have two := Nat.mul_le_mul_left c.copies (show 3 + 3*EVM.words n + EVM.memCost (c.reach+n) ≤ 3 + 3*EVM.words n + EVM.memCost (max c.reach dst+n) by omega)
  have one : 3 + 3*EVM.words n + EVM.memCost (dst+n) ≤ 3 + 3*EVM.words n + EVM.memCost (max c.reach dst+n) := by omega
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left two _) one) (Nat.le_of_eq (Nat.add_assoc _ _ _))

theorem Fee.den_mono (c : Fee) {a b : Nat} (h : a ≤ b) : c.den a ≤ c.den b := by
  unfold Fee.den
  have w : EVM.words a ≤ EVM.words b := by unfold EVM.words; omega
  have := memCost_mono (Nat.add_le_add_left h c.reach)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-- What a frame pays that hands its call to other code: before the call for the calldata, without the price of the call
itself, and behind it for the answer. -/
structure Toll where
  before : Fee
  after : Fee
  deriving DecidableEq, Repr, Inhabited

/-- The fixed code of our own contracts, see `prologue`. -/
def Toll.own : Toll := ⟨⟨2156,1,0⟩,⟨32,1,0⟩⟩

theorem Toll.own_before (n : Nat) : Toll.own.before.den n = moving n + 2156 := by
  unfold Fee.den moving Toll.own; dsimp only; rw [Nat.zero_add]; omega

theorem Toll.own_after (n : Nat) : Toll.own.after.den n = moving n + 32 := by
  unfold Fee.den moving Toll.own; dsimp only; rw [Nat.zero_add]; omega

/-! ### The call -/

variable [H : Hash] {j K : State} {f : Frame} {p : Process} {a : Outcome}

/-- The world after the call, if the frame goes on. -/
def returned (K : State) (x : Address) (b : Outcome) : State :=
  {(if b.exit.success then b.pending else K.touch x) with depth := K.depth}

/-- The frame of the other code, with all but one 64th of `G` gas. -/
def relayed (f : Frame) (x : Address) (args : Bytes) (G : Nat) : Frame :=
  {f with codeAt := x, data := args, gas := G - G/64}

/-- `before` and `after n` are the prices of the instructions around the call, if the answer has `n` bytes.
    `verdict` is the end of the frame and `world` what it leaves. -/
inductive Relay (j K : State) (f : Frame) (x : Address) (args : Bytes) (before : Nat) (after : Nat → Nat)
    (verdict : Bool → State → Bytes → Exit) (world : State → State) (a : Outcome) : Prop
  /-- Nothing has been called. -/
  | short (low : f.gas < before + 2600) (out : a = ⟨j,.exception,0,[]⟩)
  /-- More than 1024 calls would be open. -/
  | deep (full : 1024 ≤ K.depth) (fail : a.exit.success = false) (back : a.pending = j) (seen : a.observed = [])
  /-- The other code has answered `b`, and the frame ends as it says. -/
  | called (G : Nat) (b : Outcome) (paid : f.gas ≤ G + before + 2600)
      (child : run (lentWorld K x) (relayed f x args G) = some b)
      (asks : ∀ h ∈ Storage.hashed (lentWorld K x) (start (lentWorld K x) (relayed f x args G)), h ∈ Storage.hashed j (start j f))
      (sane : Sane j f → Sane (lentWorld K x) (relayed f x args G))
      (seen : a.observed = ⟨.delegateCall,relayed f x args G,b.exit,b.gasLeft⟩ :: b.observed)
      (exit : a.exit = verdict b.exit.success (returned K x b) (data b.exit))
      (left : a.pending = if a.exit.success then world (returned K x b) else j)
  /-- It has answered, but the gas does not suffice to pass the answer on. -/
  | late (G : Nat) (b : Outcome) (paid : f.gas ≤ G + before + 2600)
      (child : run (lentWorld K x) (relayed f x args G) = some b)
      (asks : ∀ h ∈ Storage.hashed (lentWorld K x) (start (lentWorld K x) (relayed f x args G)), h ∈ Storage.hashed j (start j f))
      (sane : Sane j f → Sane (lentWorld K x) (relayed f x args G))
      (seen : a.observed = ⟨.delegateCall,relayed f x args G,b.exit,b.gasLeft⟩ :: b.observed)
      (low : G/64 + b.gasLeft < after (data b.exit).length)
      (exit : a.exit = .exception) (back : a.pending = j)

/-- The other code leaves the supported machine, and the frame waits for ever. -/
structure Lost (j K : State) (f : Frame) (x : Address) (args : Bytes) : Prop where
  run : run j f = none
  top : LocalCreate.run j f = none
  child : ∃ G, Execution.run (lentWorld K x) (relayed f x args G) = none ∧
    (Sane j f → Sane (lentWorld K x) (relayed f x args G)) ∧ (precompile x = false →
      ∀ h ∈ Storage.hashed (lentWorld K x) (start (lentWorld K x) (relayed f x args G)), h ∈ Storage.hashed j (start j f))

/-- What is known about the instructions behind the call. -/
def Closes (R : Bytes) (me : Address) (pc : Nat) (st : List Nat) (after : Nat → Nat)
    (verdict : Bool → State → Bytes → Exit) (world : State → State) : Prop :=
  ∀ (r : Process) (g : Nat) (m : Bytes) (J : State) (ok : Bool), J.ledger.code r.env.codeAt = R → r.env.owner = me →
    ∃ q left, Goes (after r.returnData.length) (put r g ⟨pc,(if ok then 1 else 0)::st,m⟩ J) q ∧ q.journal = world J ∧
      step q = .halt (verdict ok J r.returnData) left

/-- A process that comes to an end, or runs out of gas on the way. -/
theorem Goes.ends {c left : Nat} {r q : Process} {e : Exit} (go : Goes c r q) (stop : step q = .halt e left) (j : State) :
    Execution.eval j r = some ⟨if e.success then q.journal else j,e,left,r.observations⟩ ∨
      r.env.gas < c ∧ Execution.eval j r = some ⟨j,.exception,0,r.observations⟩ := by
  cases go with
  | on steps _ =>
    refine .inl ((steps.eval j).trans ((halt stop j).trans ?_))
    unfold close
    rw [steps.seen]
  | out s steps stop low =>
    refine .inr ⟨low,(steps.eval j).trans ((halt stop j).trans ?_)⟩
    unfold close
    rw [steps.seen]; rfl

/-- What the rest of a frame hashes, the frame hashes. -/
theorem Steps.asks {p q : Process} (a : Steps p q) : ∀ b ∈ Storage.hashed j q, b ∈ Storage.hashed j p := by
  induction a with
  | refl => exact fun _ m => m
  | next act _ ih => exact fun b m => Storage.hashed_next act (World.Execution.next_lt act) b (ih b m)

theorem Steps.fit {p q : Process} (a : Steps p q) (fit : Fit p) : Fit q := by
  induction a with
  | refl => exact fit
  | next act _ ih => exact ih (fit.next act)

/-- A frame whose call never returns does not return either, also as the outer frame. -/
theorem Steps.stalled {p q : Process} {t : Call} (a : Steps p q) (act : step q = .enter t)
    (none_ : Execution.run t.entry t.child = none) {n : Nat} (low : p.env.gas < n) : (stalled n p).isSome := by
  induction a generalizing n with
  | refl =>
    cases n with
    | zero => omega
    | succ n => rw [Core.stalled,step_known (by rw [act]; nofun),act]; dsimp only; rw [none_]; rfl
  | next here _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Core.stalled,step_known (by rw [here]; nofun),here]
      exact ih act (by have := World.Execution.next_lt here; omega)

/-- The frame arrives at the call with the arguments in memory. -/
theorem relay {R : Bytes} {me : Address} {before : Nat} {after : Nat → Nat} {verdict : Bool → State → Bytes → Exit}
    {world : State → State} {g pc w len q o oo : Nat} {st : List Nat} {m D : Bytes} (native : precompile f.codeAt = false)
    (owner : f.owner = me) (code : j.ledger.code f.codeAt = R) (same : K.ledger.code = j.ledger.code)
    (go : Goes before (start j f) (put {start j f with returnData := D} g ⟨pc,q::w::o::len::oo::0::st,m⟩ K)) (all : g ≤ q)
    (call : Byte (start j f) K pc 0xf4) (fits : len = 0 ∨ o + len ≤ m.length) (ends : Closes R me (pc+1) st after verdict world)
    (no : ∀ J D, (verdict false J D).success = false) :
    let x : Address := Fin.ofNat (2^160) w
    (∃ a, run j f = some a ∧ Relay j K f x (EVM.slice m o len) before after verdict world a) ∨
      Lost j K f x (EVM.slice m o len) := by
  intro x
  have opened : run j f = eval j (start j f) := by unfold run; exact ite_eq_right (by simp [native])
  have dead (h : ∃ r, Steps (start j f) r ∧ step r = .halt .exception 0) :
      run j f = some ⟨j,.exception,0,[]⟩ := by
    obtain ⟨r,steps,stop⟩ := h
    rw [steps.run native stop]
    unfold close
    rw [steps.seen]; rfl
  cases go with
  | out r steps stop low => exact .inl ⟨_,dead ⟨r,steps,stop⟩,.short (Nat.lt_of_lt_of_le low (Nat.le_add_right _ _)) rfl⟩
  | on steps paid =>
    obtain ⟨poor,deep,rich⟩ := delegate_step (p := {start j f with returnData := D}) (j := K) (g := g) (q := q) (a := w) (o := o) (oo := oo) (st := st) call fits
    have fee : reachFee K x ≤ 2600 := by unfold reachFee; split <;> decide
    have paid : f.gas ≤ g + before := paid
    by_cases low : g < reachFee K x
    · exact .inl ⟨_,dead ⟨_,steps,poor low⟩,.short (by omega) rfl⟩
    have low := Nat.le_of_not_lt low
    by_cases full : 1024 ≤ K.depth
    · have act := deep low full
      obtain ⟨q,left,go,_,stop⟩ := ends {start j f with returnData := []} (g - reachFee K x) (whole m) (K.touch x) false
        ((congrFun same _).trans code) owner
      have start_ := (steps.eval j).trans (eval_next act j)
      have bad := no (K.touch x) []
      rcases go.ends stop j with e | ⟨_,e⟩
      · refine .inl ⟨_,opened.trans (start_.trans e),.deep full bad ?_ (rfl : (start j f).observations = [])⟩
        exact ite_eq_right (by rw [show verdict false (K.touch x) _ = verdict false (K.touch x) [] from rfl,bad]; decide)
      · exact .inl ⟨_,opened.trans (start_.trans e),.deep full rfl rfl (rfl : (start j f).observations = [])⟩
    · obtain ⟨t,act,entry,child,back⟩ := rich low (Nat.lt_of_not_le full)
      have came := entered_step act
      have start_ := (steps.eval j).trans (eval_enter came j)
      generalize size : g - reachFee K x = G at child back
      have part : granted G q = G - G/64 := Nat.min_eq_right (by omega)
      have mine : t.child = relayed f x (EVM.slice m o len) G := by
        rw [child,part,slice_whole m fits]; rfl
      have much : f.gas ≤ G + before + 2600 := by omega
      rw [entry,mine] at start_
      cases ran : run (lentWorld K x) (relayed f x (EVM.slice m o len) G) with
      | none =>
        rw [ran] at start_
        refine .inr ⟨opened.trans start_,?_,G,ran,fun s => ?_,fun other => ?_⟩
        · rw [LocalCreate.run,ite_eq_right (by simp [native])]
          exact stalled_none (steps.stalled act (by rw [entry,mine]; exact ran) (Nat.lt_succ_self _))
        · have := (steps.fit s.start).enter act
          rwa [entry,mine] at this
        · have cheap := World.Execution.child_gas came
          have below := Storage.hashed_child (entry := j) act (by rw [mine]; exact other) cheap
          rw [entry,mine] at below
          exact fun h m => steps.asks h (below h m)
      | some b =>
        rw [ran] at start_
        have kept := resume_code act (a := b) (by rw [entry,mine]; exact ran)
        have back := back b
        rw [← child,mine,part] at back
        change _ = eval j (resume t b) at start_
        rw [back] at start_ kept
        obtain ⟨q,left,go,world_,stop⟩ := ends {start j f with
            returnData := data b.exit, observations := [⟨.delegateCall,relayed f x (EVM.slice m o len) G,b.exit,b.gasLeft⟩] ++ b.observed}
          (G - (G - G/64) + b.gasLeft) (whole m) (returned K x b) b.exit.success
          ((congrFun (kept.trans same) _).trans code) owner
        have rest : G - (G - G/64) = G/64 := by omega
        have asks : ∀ h ∈ Storage.hashed (lentWorld K x) (start (lentWorld K x) (relayed f x (EVM.slice m o len) G)),
            h ∈ Storage.hashed j (start j f) := by
          have cheap := World.Execution.child_gas came
          have below := Storage.hashed_child (entry := j) act (by rw [mine]; exact run_native ran) cheap
          rw [entry,mine] at below
          exact fun h m => steps.asks h (below h m)
        have sane : Sane j f → Sane (lentWorld K x) (relayed f x (EVM.slice m o len) G) := fun s => by
          have := (steps.fit s.start).enter act
          rwa [entry,mine] at this
        rcases go.ends stop j with e | ⟨less,e⟩
        · refine .inl ⟨_,opened.trans (start_.trans e),.called G b much ran asks sane rfl rfl ?_⟩
          rw [← world_]
        · refine .inl ⟨_,opened.trans (start_.trans e),.late G b much ran asks sane rfl ?_ rfl rfl⟩
          rw [← rest]; exact less

/-! ### The two uses -/

/-- The answer of the other code is the answer. -/
def passed (ok : Bool) (_ : State) (D : Bytes) : Exit := if ok then .returned D else .reverted D

/-- The upgrade holds if the other code succeeded and now a later version runs. -/
def settled (n : Nat) (me : Address) (ok : Bool) (J : State) (D : Bytes) : Exit :=
  if ok = true ∧ n < seatOf J me >>> 160 then .returned [] else .reverted D

/-- The account that names the code of the running version. -/
def seated (j : State) (me : Address) : Address := Fin.ofNat (2^160) (seatOf j me)

variable {R : Bytes} {n : Nat} {me : Address} {q : Process}

/-- A call of the account while a later version runs. Its code gets the whole call. -/
theorem forwarded (F : Fronted R n) (own : Own me f) (native : precompile me = false) (code : j.ledger.code me = R)
    (later : n < seatOf j me >>> 160) :
    let K := glance j me seatSlot
    let before := Toll.own.before.den f.data.length
    let after := Toll.own.after.den
    (∃ a, run j f = some a ∧ Relay j K f (seated j me) f.data before after passed id a) ∨
      Lost j K f (seated j me) f.data := by
  intro K before after
  obtain ⟨owner,here⟩ := own
  have code' : j.ledger.code f.codeAt = R := by rw [here]; exact code
  have one := (head_goes (p := start j f) (g := f.gas) (j := j) F.head code').goes
  rw [show (start j f).env.owner = me from owner,ite_eq_left later] at one
  have price := headPrice_le (j.warmSlot me seatSlot) (n < seatOf j me >>> 160)
  generalize f.gas - headPrice (j.warmSlot me seatSlot) (n < seatOf j me >>> 160) = g₁ at one
  obtain ⟨g₂,two⟩ := forward_goes (p := start j f) (g := g₁) (j := K) F code' (seatOf j me)
  have go : Goes before (start j f) _ := (one.trans two).more (by
    change _ + (moving f.data.length + 18) ≤ Toll.own.before.den f.data.length; rw [Toll.own_before]; omega)
  have all := relay (D := []) (K := K) (after := after) (verdict := passed) (world := id) (by rw [here]; exact native) owner code' rfl go (Nat.le_refl _)
    (F.byte (p := start j f) code' 44 0xf4 rfl) (.inr (by rw [Nat.zero_add]; exact Nat.le_refl _)) (fun r g m J ok codeR _ => by
      obtain ⟨q,left,go,world,stop⟩ := forward_ends (p := r) (g := g) (m := m) (j := J) F codeR (seatOf j me)
        (if ok then 1 else 0) (by cases ok <;> simp)
      refine ⟨q,left,go.more (Nat.le_of_eq (Toll.own_after _).symm),world,stop.trans ?_⟩
      cases ok <;> rfl) (fun _ _ => rfl)
  rw [show EVM.slice (start j f).env.data 0 (start j f).env.data.length = f.data from slice_self _] at all
  exact all

/-- The call that upgrades, from the place where the version gives up. `cost` is its price up to there. -/
theorem handed_over (F : Fronted R n) (own : Own me f) (native : precompile me = false) (code : j.ledger.code me = R)
    (go : Steps (start j f) q) (at_ : q.cpu.pc = 59) (w : q.cpu.stack.length ≤ 1000) {cost : Nat}
    (paid : f.gas ≤ q.env.gas + cost) :
    let x : Address := Fin.ofNat (2^160) (nextWord f.data)
    let after := fun k => moving k + 2160
    (∃ a, run j f = some a ∧ Relay j q.journal f x (handed f.data) (cost + 39) after (settled n me)
        (glance · me seatSlot) a) ∨
      Lost j q.journal f x (handed f.data) := by
  intro x after
  obtain ⟨owner,here⟩ := own
  have code' : j.ledger.code f.codeAt = R := by rw [here]; exact code
  have same := go.code
  have codeK : q.journal.ledger.code f.codeAt = R := (congrFun same _).trans code'
  have form : q = put {start j f with returnData := q.returnData} q.env.gas ⟨59,q.cpu.stack,q.cpu.memory⟩ q.journal := by
    rw [← at_]; exact go.form
  obtain ⟨g₂,M,two,fits,args⟩ := handover_goes (p := {start j f with returnData := q.returnData}) (g := q.env.gas) (m := q.cpu.memory) F codeK
    (st := q.cpu.stack) (by omega)
  have go : Goes (cost + 39) (start j f) _ := (Goes.on (form ▸ go) paid).trans two
  have all := relay (D := q.returnData) (after := after) (verdict := settled n me) (world := (glance · me seatSlot)) (by rw [here]; exact native)
    owner code' same go (Nat.le_refl _) (F.byte (p := start j f) codeK 73 0xf4 rfl) (.inr (by rw [Nat.zero_add]; exact fits)) (fun r g m J ok codeR ownerR => by
      obtain ⟨q,left,go,world,stop⟩ := handover_ends (p := r) (g := g) (m := m) (j := J) F codeR (st := q.cpu.stack) (by omega)
        (if ok then 1 else 0) (by cases ok <;> simp)
      refine ⟨q,left,go,ownerR ▸ world,stop.trans ?_⟩
      rw [ownerR]
      unfold settled
      cases ok <;> simp) (fun _ _ => by unfold settled; rfl)
  rw [args] at all
  exact all

end Hence.Core.Sound
