import FormalEVM.IR.PackedRouter
import FormalEVM.IR.GatedLinear
import FormalEVM.World.Reject

/-! Checked selector router with an optional transient lock. Costs and decoded
    methods use the ordinary Bucket plan. A gate jumps directly to
    rejection, without passing through the empty-calldata receive arm. -/
namespace FormalEVM.IR.GatedBucket
open EVM Region
open Bucket (Mode Plan Method select group missCost groupCost)
set_option maxHeartbeats 900000

def indexed (p : Plan) := match p.encoding with
  | .indexed | .absolute | .sizedAbsolute _ => true
  | _ => false

def absolute (p : Plan) := match p.encoding with
  | .absolute | .sizedAbsolute _ => true
  | _ => false

/-- Only the sized router can fold a short-input check into a non-nullary
    method's CALLDATASIZE gate. FixedEntry also checks the exact width. -/
def merged (p : Plan) (tag : Nat) := match p.encoding with
  | .sizedAbsolute ts => decide (tag % 256 = 0) && ts.contains tag
  | _ => false

def landing (p : Plan) (m : Method) :=
  if merged p m.tag then m.pc else GatedLinear.landing m

theorem ordinary {p : Plan} (enc : indexed p = false) (tag : Nat) : merged p tag = false := by
  cases e : p.encoding <;> simp [indexed,merged,e] at enc ⊢

theorem ordinaryLanding {p : Plan} (enc : indexed p ≠ true) : landing p = GatedLinear.landing := by
  funext m
  simp [landing,ordinary (by simpa using enc : indexed p = false)]

/-- PC and tariff of the selector prefix. Local routers start directly with
    CALLDATALOAD and cannot provide a proof of Gate.Installed. -/
def startPC (guarded : Bool) : Nat := if guarded then 5 else 0
def gateFee (guarded : Bool) : Nat := if guarded then 115 else 0

def miss (p : Plan) (guarded : Bool := true) := if absolute p then startPC guarded + 44 else if guarded then 56 else 48

def rejectPC (p : Plan) (guarded : Bool := true) :=
  if indexed p then (if p.fallback.isSome then miss p guarded + 7 else miss p guarded)
  else if Packed.active p then Packed.reject p
  else if p.encoding == .linear8 then GatedLinear.miss1 p (startPC guarded) else GatedLinear.miss p (startPC guarded)

def cost (p : Plan) (i : Input) :=
  if Packed.active p then Packed.price p (sig i)
  else if indexed p then headCost p.mode (absolute p) + groupCost p i (group p (p.mode.index (sig i)))
  else GatedLinear.cost p i

def bounded (p : Plan) (limit : Nat) :=
  if Packed.active p then decide (1 ≤ limit)
  else if indexed p then Bucket.bounded p limit else decide (p.methods.length ≤ limit)

def absent (p : Plan) (i : Input) (guarded : Bool := true) :=
  if i.data.length = 0 then p.fallback.getD (rejectPC p guarded) else rejectPC p guarded

def target (p : Plan) (i : Input) (guarded : Bool := true) := ((select p i).map Method.pc).getD (absent p i guarded)

def landingPC (p : Plan) (i : Input) (guarded : Bool := true) :=
  ((select p i).map (landing p)).getD (absent p i guarded)

def validMiss (c : Bytes) (p : Plan) (guarded : Bool := true) :=
  decide (miss p guarded ∈ jumpdests c) && reject c (rejectPC p guarded) &&
  match p.fallback with
  | none => true
  | some f => sees c (miss p guarded) [.op 0x5b,.op 0x36,.op 0x15,.lit 2 f,.op 0x57] && decide (f ∈ jumpdests c)

def validGroup (c : Bytes) (p : Plan) (guarded : Bool := true) := fun k =>
  let a := entry c k (absolute p) (startPC guarded)
  let ms := group p k
  let last := a + 1 + 11 * ms.length
  decide (a ∈ jumpdests c) &&
  if ms.isEmpty then decide (a = miss p guarded)
  else dispatch Method.tag (landing p) c last (a+1) ms && sees c last [.lit 1 (miss p guarded),.op 0x56]

def outputs (p : Plan) (guarded : Bool := true) := rejectPC p guarded :: (p.fallback.toList ++ p.methods.map Method.pc)

def selector (c : Bytes) (p : Plan) (guarded : Bool := true) :=
  if indexed p then head c p.mode (absolute p) (startPC guarded) && validMiss c p guarded && (List.range 32).all (validGroup c p guarded)
  else p.fallback.isNone && if p.encoding == .linear8 then GatedLinear.check1 c p (startPC guarded) else GatedLinear.check c p (startPC guarded)

def admission (c : Bytes) (p : Plan) (sized guarded : Bool) :=
  if Packed.active p then sized && !guarded && Packed.check c p else selector c p guarded

/-- The ordinary service router requires a selector match to imply four
    available bytes. Fixed entries may discharge this obligation with a
    verified prologue. They have no empty-calldata receive arm. -/
def check (c : Bytes) (p : Plan) (sized : Bool := false) (guarded : Bool := true) :=
  (if guarded then sees c 0 [.op 0x5f,.op 0x5c,.lit 1 (rejectPC p guarded),.op 0x57] else true) &&
  reject c (rejectPC p guarded) && admission c p sized guarded &&
  p.methods.all (fun m => if m.tag % 256 = 0 then
    sized && (if merged p m.tag then sees c (m.pc+5) [.op 0x36]
      else decide (8 ≤ m.pc) &&
      sees c (GatedLinear.landing m) [.op 0x5b,.lit 1 4,.op 0x36,.op 0x10,.lit 1 (rejectPC p guarded),.op 0x57])
    else true) &&
  decide ((p.methods.map Method.tag).Nodup ∧ (outputs p guarded).Nodup)

variable {guarded sized : Bool} {c : Bytes} {p : Plan} {i : Input} {m : Method} {n : Nat}

/-- A folded landing must include CALLDATASIZE exactly where the short
    value-only ABI gate would execute JUMPI. -/
theorem sizedLanding (ok : check c p true guarded = true) (mem : m ∈ p.methods)
    (hit : merged p m.tag = true) : (c[m.pc+5]?.getD 0).toNat = 0x36 := by
  have suffix : m.tag % 256 = 0 := by
    unfold merged at hit
    split at hit
    · exact of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1
    · contradiction
  have a := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 m mem
  simpa [suffix,hit,sees] using a

theorem packed (ok : check c p sized guarded = true) (pk : Packed.active p = true) :
    sized = true ∧ guarded = false ∧ Packed.check c p = true ∧ indexed p = false := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2
  simp only [admission,pk,↓reduceIte,Bool.and_eq_true,Bool.not_eq_true'] at h
  refine ⟨h.1.1,h.1.2,h.2,?_⟩
  cases e : p.encoding <;> simp [Packed.active,indexed,e] at pk ⊢

theorem inactive (ok : check c p false guarded = true) : Packed.active p = false := by
  cases pk : Packed.active p
  · rfl
  · exact Bool.false_ne_true (packed ok pk).1 |>.elim

private theorem noMatch (enc : indexed p = true) (op : validMiss c p guarded = true) :
    Path c i ⟨miss p guarded,[sig i],[]⟩ (missCost p) ⟨absent p i guarded,[sig i],[]⟩ := by
  have code := (Bool.and_eq_true_iff.mp op).2
  cases h : p.fallback with
  | none =>
    simp only [missCost,absent,rejectPC,enc,h,Option.isSome_none,Option.getD_none,
      Bool.false_eq_true,↓reduceIte,ite_self]
    exact .refl _
  | some f =>
    simp only [h,sees,Bool.and_eq_true,decide_eq_true_eq] at code
    obtain ⟨⟨a,b,d,⟨e,v⟩,j,_⟩,ok⟩ := code
    simp only [missCost,absent,rejectPC,enc,h,Option.isSome_some,Option.getD_some,↓reduceIte]
    refine Path.first (g := 1) (b := ⟨miss p guarded+1,[sig i],[]⟩) ?_ (by simp) ?_
    · simp only [step,a]
    refine Path.first (g := 2) (b := ⟨miss p guarded+2,[i.data.length,sig i],[]⟩) ?_ (by simp) ?_
    · simp only [step,b]
    refine Path.first (g := 3) (b := ⟨miss p guarded+3,[flag (i.data.length = 0),sig i],[]⟩) ?_ (by simp) ?_
    · simp only [step,d]
    refine Path.first (push2 e v) (by simp) ?_
    refine Path.first (Proof.Steps.conditional j ok) (by simp) ?_
    by_cases empty : i.data.length = 0 <;> simp [flag,empty] <;> exact .refl _

private theorem skip {pc : Nat} (enc : indexed p = true) (op : sees c pc [.lit 1 (miss p guarded),.op 0x56] = true)
    (valid : validMiss c p guarded = true) :
    Path c i ⟨pc,[sig i],[]⟩ (11 + missCost p) ⟨absent p i guarded,[sig i],[]⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at op
  obtain ⟨⟨a,v⟩,j,_⟩ := op
  have good : miss p guarded ∈ jumpdests c :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  refine Path.trans (cost := 11) ?_ (noMatch enc valid)
  refine Path.first (Proof.Steps.push1 a v) (by simp) ?_
  refine Path.first (g := 8) (b := ⟨miss p guarded,[sig i],[]⟩) ?_ (by simp) (.refl _)
  simp only [step,j,ite_eq_left good]

private theorem follow {k : Nat} (enc : indexed p = true) (valid : validMiss c p guarded = true) (op : validGroup c p guarded k = true) :
    Path c i ⟨entry c k (absolute p) (startPC guarded),[sig i],[]⟩ (groupCost p i (group p k))
      ⟨((lookup Method.tag (sig i) (group p k)).map (landing p)).getD (absent p i guarded),[sig i],[]⟩ := by
  obtain ⟨good,code⟩ := Bool.and_eq_true_iff.mp op
  by_cases empty : (group p k).isEmpty = true
  · rw [ite_eq_left empty,decide_eq_true_eq] at code
    rw [List.isEmpty_iff.mp empty,code]
    simpa [groupCost,charge,lookup] using (noMatch (i := i) enc valid)
  · rw [ite_eq_right empty] at code
    obtain ⟨arms,last⟩ := Bool.and_eq_true_iff.mp code
    have here := Compact.atJumpdest (x := sig i) (i := i) (of_decide_eq_true good)
    have path := here.trans (Region.route Method.tag (landing p) (group p k) arms)
    cases found : lookup Method.tag (sig i) (group p k) with
    | none =>
      simp only [groupCost,empty,found,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      rw [found] at path
      exact path.trans (skip enc last valid)
    | some m =>
      simp only [groupCost,empty,found,Option.isSome_some,↓reduceIte,Nat.add_zero]
      rw [found] at path
      exact path

private theorem exactGroup (p : Plan) (i : Input) :
    lookup Method.tag (sig i) (group p (p.mode.index (sig i))) = select p i := by
  rw [group,lookup,List.find?_filter,select,lookup]
  congr 1
  funext m
  by_cases eq : sig i = m.tag <;> simp [eq]

/-- Complete first-stage path over the final bytes and actual jump destinations.
    No body semantics, address checks or callvalue conditions are assumed. -/
theorem toLanding (i : Input) (ok : check c p sized guarded = true) (plain : Packed.active p = false) :
    Path c i ⟨startPC guarded,[],[]⟩ (cost p i) ⟨landingPC p i guarded,[sig i],[]⟩ := by
  simp only [check,admission,plain,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at ok
  have valid := ok.1.1.2
  by_cases enc : indexed p = true
  · simp only [selector,enc,↓reduceIte,Bool.and_eq_true] at valid
    obtain ⟨⟨a,b⟩,groups⟩ := valid
    simp only [cost,plain,Bool.false_eq_true,enc,↓reduceIte]
    have arm := List.all_eq_true.mp groups _ (List.mem_range.mpr (bound i a))
    have dest := of_decide_eq_true (Bool.and_eq_true_iff.mp arm).1
    have tail := follow (i := i) enc b arm
    rw [exactGroup] at tail
    exact (arrive a dest).trans tail
  · simp only [selector,enc,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Option.isNone_iff_eq_none] at valid
    by_cases h : (p.encoding == .linear8) = true
    · rw [ite_eq_left h] at valid
      simpa [cost,plain,landingPC,ordinaryLanding enc,absent,rejectPC,enc,h,valid.1] using GatedLinear.route1 i valid.2
    · rw [ite_eq_right h] at valid
      simpa [cost,plain,landingPC,ordinaryLanding enc,absent,rejectPC,enc,h,valid.1] using GatedLinear.route i valid.2

theorem distinct (ok : check c p sized guarded = true) :
    (p.methods.map Method.tag).Nodup ∧ (outputs p guarded).Nodup :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2

private theorem hit {ms : List Method} (tags : (ms.map Method.tag).Nodup) (member : m ∈ ms) :
    lookup Method.tag m.tag ms = some m := by
  induction ms with
  | nil => simp at member
  | cons n ns ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp tags
    rcases List.mem_cons.mp member with rfl | there
    · simp [lookup]
    have ne : m.tag ≠ n.tag := fun eq => fresh (List.mem_map.mpr ⟨m,there,eq⟩)
    simpa [lookup,ne] using ih rest there

/-- The exact tag is necessary and sufficient for an installed method.
    Two distinct methods cannot be selected, even if their indices collide. -/
theorem selected (ok : check c p sized guarded = true) :
    select p i = some m ↔ m ∈ p.methods ∧ sig i = m.tag := by
  constructor
  · intro h
    exact ⟨List.mem_of_find?_eq_some h,of_decide_eq_true (List.find?_some (p := fun n : Method => decide (sig i = n.tag)) h)⟩
  · rintro ⟨member,eq⟩
    rw [select,eq]
    exact hit (distinct ok).1 member

theorem unique {n : Method} (ok : check c p sized guarded = true)
    (hm : m ∈ p.methods) (hn : n ∈ p.methods) (x : sig i = m.tag) (y : sig i = n.tag) :
    m = n := by
  have u := (selected (i := i) ok).mpr ⟨hm,x⟩
  have v := (selected (i := i) ok).mpr ⟨hn,y⟩
  exact Option.some.inj (u.symm.trans v)

theorem absent_iff : select p i = none ↔ ∀ m ∈ p.methods, sig i ≠ m.tag := by
  simp [select,lookup,List.find?_eq_none]

theorem longEnough (ok : check c p false guarded = true) (chosen : select p i = some m) :
    4 ≤ i.data.length := by
  obtain ⟨member,eq⟩ := (selected ok).mp chosen
  apply Compact.fullSelector
  rw [eq]
  have a := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).2 m member
  intro z
  simp [z] at a

/-- Every short input, even one padded to a live bucket, misses all tags. -/
theorem short (ok : check c p false guarded = true) (tiny : i.data.length < 4) : select p i = none := by
  cases h : select p i with
  | none => rfl
  | some _ => exact False.elim (Nat.not_le_of_gt tiny (longEnough ok h))

theorem route (i : Input) (ok : check c p false guarded = true) :
    Path c i ⟨startPC guarded,[],[]⟩ (cost p i) ⟨target p i guarded,[sig i],[]⟩ := by
  have r := toLanding i ok (inactive ok)
  cases h : select p i with
  | none => simpa only [landingPC,target,h,Option.map_none] using r
  | some m =>
    have a := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp ok).1).2 m ((selected ok).mp h).1
    have nz : m.tag % 256 ≠ 0 := by intro z; simp [z] at a
    simpa [landingPC,target,h,landing,GatedLinear.landing,nz] using r

theorem enter (ok : check c p false guarded = true) (member : m ∈ p.methods) (eq : sig i = m.tag) :
    Path c i ⟨startPC guarded,[],[]⟩ (cost p i) ⟨m.pc,[m.tag],[]⟩ := by
  have h := (selected (i := i) ok).mpr ⟨member,eq⟩
  simpa only [target,h,eq,Option.map_some,Option.getD_some] using route i ok

theorem empty {f : Nat} (ok : check c p false guarded = true) (enabled : p.fallback = some f)
    (zero : i.data.length = 0) : Path c i ⟨startPC guarded,[],[]⟩ (cost p i) ⟨f,[sig i],[]⟩ := by
  have h := short (i := i) ok (by omega)
  simpa [target,h,absent,enabled,zero] using route i ok

private theorem refusedAt (ok : check c p sized guarded = true) (plain : Packed.active p = false) (unknown : select p i = none)
    (nonempty : i.data.length ≠ 0 ∨ p.fallback = none) :
    Path c i ⟨startPC guarded,[],[]⟩ (cost p i) ⟨rejectPC p guarded,[sig i],[]⟩ := by
  rcases nonempty with h | h <;> simpa [landingPC,unknown,absent,h] using toLanding i ok plain

theorem refused (ok : check c p false guarded = true) (unknown : select p i = none)
    (nonempty : i.data.length ≠ 0 ∨ p.fallback = none) :
    Path c i ⟨startPC guarded,[],[]⟩ (cost p i) ⟨rejectPC p guarded,[sig i],[]⟩ :=
  refusedAt ok (inactive ok) unknown nonempty

private theorem length_fee (ms : List Method) (t : Nat) :
    charge Method.tag t ms ≤ 22*ms.length := by
  induction ms with
  | nil => simp [charge]
  | cons m ms ih =>
    rw [charge,List.length_cons]
    split <;> omega

theorem cost_bound (ok : check c p sized guarded = true) (limit : bounded p n = true) (i : Input) :
    cost p i ≤ 74 + 22*n := by
  cases plain : Packed.active p
  case true =>
    simp only [cost,bounded,plain,↓reduceIte,decide_eq_true_eq] at limit ⊢
    unfold Packed.price Indexed.price
    dsimp only
    split <;> (try split) <;> (try split) <;> omega
  simp only [cost,bounded,plain,Bool.false_eq_true,↓reduceIte] at limit ⊢
  by_cases enc : indexed p = true
  case neg =>
    simp [enc,GatedLinear.cost] at limit ⊢
    have h := length_fee p.methods (sig i)
    omega
  simp only [enc,↓reduceIte] at limit
  simp only [enc,↓reduceIte]
  have op : head c p.mode (absolute p) (startPC guarded) = true := by
    simp only [check,admission,plain,Bool.false_eq_true,selector,enc,↓reduceIte,Bool.and_eq_true] at ok
    exact ok.1.1.2.1.1
  let ms := group p (p.mode.index (sig i))
  have length : ms.length ≤ n :=
    of_decide_eq_true (List.all_eq_true.mp limit _ (List.mem_range.mpr (bound i op)))
  have fee : headCost p.mode (absolute p) ≤ 42 := by
    cases p.mode <;> cases absolute p <;> simp [headCost,Mode.cost]
  have h := Nat.le_trans (length_fee ms (sig i)) (Nat.mul_le_mul_left 22 length)
  change headCost p.mode (absolute p) + groupCost p i ms ≤ _
  unfold groupCost missCost
  dsimp only
  split <;> split <;> (try split) <;> omega


theorem deny (ok : check c p sized guarded = true) : reject c (rejectPC p guarded) = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.1.1.2

theorem rejection (ok : check c p sized guarded = true) :
    World.Execution.Gate.Deny c (rejectPC p guarded) := by
  have bad := deny ok
  simp only [reject,sees,Bool.and_eq_true,decide_eq_true_eq] at bad
  obtain ⟨⟨j,k,l,r,_⟩,_⟩ := bad
  exact ⟨j,k,l,r⟩

theorem installed (ok : check c p sized = true) :
    World.Execution.Gate.Installed c (rejectPC p) := by
  have bad := deny ok
  simp only [check,Bool.and_eq_true] at ok
  have h := ok.1.1.1.1
  simp only [↓reduceIte] at h
  simp only [reject,sees,Bool.and_eq_true,decide_eq_true_eq] at bad h
  obtain ⟨a,b,⟨c₁,v⟩,e,_⟩ := h
  obtain ⟨⟨j,k,l,r,_⟩,dest⟩ := bad
  exact ⟨⟨a,b,c₁,v,e,dest⟩,⟨j,k,l,r⟩⟩

open World.Execution

variable {j : State} {f : World.Frame} {k : Nat} {b : EVM.Frame}

/-- Compositional entry for arbitrary validated continuations from pc 5. -/
theorem prepend (ok : check c p sized = true) (code : j.ledger.code f.codeAt = c)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (path : EVM.Path c (World.Pure.input f) ⟨5,[],[]⟩ k b) :
    Gate.Linear (start j f) (115 + k) (next (start j f) (115+k) b j) := by
  subst c
  have pre := Gate.Check.opened (p := start j f) (installed ok).gate
    (by change (0:Nat) ≤ 1022; decide) free
  have tail := Gate.Linear.pure (p := Gate.opened (start j f)) (cost := k) (cpu := b) path
  simpa only [Gate.opened,Gate.moved,next,World.Execution.start,Nat.sub_sub] using pre.trans tail

theorem prependAt (ok : check c p sized guarded = true) (code : j.ledger.code f.codeAt = c)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (path : EVM.Path c (World.Pure.input f) ⟨startPC guarded,[],[]⟩ k b) :
    Gate.Linear (start j f) (gateFee guarded + k) (next (start j f) (gateFee guarded+k) b j) := by
  cases guarded
  · subst c
    rw [show gateFee false = 0 from rfl, Nat.zero_add]
    exact Gate.Linear.pure (p := start j f) path
  · exact prepend ok code free path

def fee (p : Plan) (f : World.Frame) (guarded : Bool := true) :=
  gateFee guarded + cost p (World.Pure.input f)

def ready (p : Plan) (j : State) (f : World.Frame) : Process :=
  next (start j f) (fee p f) ⟨target p (World.Pure.input f),[sig (World.Pure.input f)],[]⟩ j

theorem opened (ok : check c p = true) (code : j.ledger.code f.codeAt = c)
    (free : j.ledger.state.transient f.owner 0 = 0) :
    Gate.Linear (start j f) (fee p f) (ready p j f) :=
  prepend ok code free (route _ ok)

/-- Every gas budget. Input, call value, calldata tail and static mode are
    arbitrary. The continuation's unsupported outcome, if any, is preserved. -/
theorem dispatch (ok : check c p = true) (code : j.ledger.code f.codeAt = c)
    (native : World.Calls.precompile f.codeAt = false) :
    World.Execution.run j f =
      if j.ledger.state.transient f.owner 0 = 0 then
        if f.gas < fee p f then some ⟨j,.exception,0,[]⟩ else eval j (ready p j f)
      else some (Gate.refusal j f.gas) := by
  subst c
  split
  next free =>
    have path := opened ok rfl free
    rw [World.Execution.run,native]
    simp only [Bool.false_eq_true,↓reduceIte]
    split
    · exact path.low (by assumption) j
    · exact path.paid (Nat.le_of_not_lt (by assumption)) j
  next busy => exact (installed ok).run_locked native busy

/-- For an unknown selector with no applicable receive arm, the whole
    frame is resolved, including the last REVERT and any OOG. -/
theorem deniedAt (ok : check c p sized guarded = true) (code : j.ledger.code f.codeAt = c)
    (native : World.Calls.precompile f.codeAt = false)
    (free : guarded = true → j.ledger.state.transient f.owner 0 = 0)
    (unknown : select p (World.Pure.input f) = none)
    (nonempty : f.data.length ≠ 0 ∨ p.fallback = none) :
    World.Execution.run j f =
      if f.gas < fee p f guarded + 5 then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas - (fee p f guarded + 5),[]⟩ := by
  let i := World.Pure.input f
  have travel : ∃ s : List Nat, s.length ≤ 1022 ∧
      EVM.Path c i ⟨startPC guarded,[],[]⟩ (cost p i) ⟨rejectPC p guarded,s,[]⟩ := by
    cases pk : Packed.active p
    · exact ⟨[sig i],by simp,refusedAt ok pk unknown nonempty⟩
    · obtain ⟨_,g,h,enc⟩ := packed ok pk
      simpa only [g,startPC,cost,rejectPC,enc,pk,Bool.false_eq_true,↓reduceIte] using
        Packed.unknown h unknown
  obtain ⟨s,room,travel⟩ := travel
  have path : Gate.Linear (start j f) (gateFee guarded + cost p i)
      (next (start j f) (gateFee guarded + cost p i) ⟨rejectPC p guarded,s,[]⟩ j) := by
    cases guarded
    · subst c
      rw [show gateFee false = 0 from rfl,Nat.zero_add]
      exact Gate.Linear.pure (p := start j f) travel
    · exact prependAt ok code (free rfl) travel
  have bad := rejection ok
  rw [← code] at bad
  rw [World.Execution.run,native]
  simp only [Bool.false_eq_true,↓reduceIte]
  let q := next (start j f) (fee p f guarded) ⟨rejectPC p guarded,s,[]⟩ j
  have visible : Gate.Deny (image q) (rejectPC p guarded) := by
    simp only [image,q,next,World.Execution.start]; exact bad
  exact Gate.Deny.linear (q := q) (s := s) (m := []) visible path rfl room j

theorem denied (ok : check c p sized guarded = true) (code : j.ledger.code f.codeAt = c)
    (native : World.Calls.precompile f.codeAt = false)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (unknown : select p (World.Pure.input f) = none)
    (nonempty : f.data.length ≠ 0 ∨ p.fallback = none) :
    World.Execution.run j f =
      if f.gas < fee p f guarded + 5 then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas - (fee p f guarded + 5),[]⟩ :=
  deniedAt ok code native (fun _ => free) unknown nonempty

end FormalEVM.IR.GatedBucket
