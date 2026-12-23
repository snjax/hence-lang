import Hence.Core.Storage.Run
import Hence.World.ExecutionHistory
import Hence.World.Fuel

/-! The same code twice, with a difference that the checker has to know about.

The certified code `V` and the running code `R` can differ, and the running
one can stand at another address than the account it works for, as under
DELEGATECALL. As long as both agree at the instructions that are executed, the
two processes go the same way. `twins` tests this for all instructions but the
one at `stop`, so a run either ends in both or arrives there in both. This
speaks about code that calls nobody and does not look at its own bytes. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash)
open World hiding Bytes
open World.Calls World.Execution

/-- The code `bs` at the address `me`. -/
def install (me : Address) (bs : Bytes) (j : State) : State :=
  {j with ledger := {j.ledger with code := fun a => if a = me then bs else j.ledger.code a}}

/-- The same process running the code `bs` of `me`. -/
def host (me : Address) (bs : Bytes) (p : Process) : Process :=
  {p with env := {p.env with codeAt := me}, journal := install me bs p.journal}

def hostAction (me : Address) (bs : Bytes) : Action → Action
  | .next q => .next (host me bs q)
  | a => a

variable {me : Address} {bs R V : Bytes} {p q r : Process}

theorem host_image : image (host me bs p) = bs := ite_eq_left rfl

/-- What an instruction can read of its code. -/
structure Like (R V : Bytes) (pc : Nat) : Prop where
  op : R[pc]?.getD 0 = V[pc]?.getD 0
  data : EVM.read (EVM.width (V[pc]?.getD 0).toNat) (R.drop (pc+1)) =
    EVM.read (EVM.width (V[pc]?.getD 0).toNat) (V.drop (pc+1))
  length : R.length = V.length
  dests : EVM.jumpdests R = EVM.jumpdests V

/-- CODECOPY, EXTCODESIZE, CREATE and the calls. -/
def special (op : Nat) : Bool := [0x39,0x3b,0xf0,0xf1,0xf4,0xfa].contains op

theorem pure_like {i : EVM.Input} {f : EVM.Frame} (h : Like R V f.pc)
    (plain : special (V[f.pc]?.getD 0).toNat = false) : EVM.step R i f = EVM.step V i f := by
  unfold EVM.step
  dsimp only
  rw [h.op,h.length,h.dests]
  have data := h.data
  generalize (V[f.pc]?.getD 0).toNat = op at *
  split <;> first
    | rfl
    | exact absurd plain (by decide)
    | rw [data]

theorem storage_like [Hash] {i : EVM.Input} {e : EVM.Storage.Env} {f : EVM.Frame} {s : EVM.Storage.State}
    (h : Like R V f.pc) (plain : special (V[f.pc]?.getD 0).toNat = false) :
    EVM.Storage.step R i e f s = EVM.Storage.step V i e f s := by
  unfold EVM.Storage.step
  rw [pure_like h plain,h.op]

theorem host_advance {cost guard : Nat} {cpu : EVM.Frame} {k : State} :
    advance (host me bs p) cost guard cpu (install me bs k) = hostAction me bs (advance p cost guard cpu k) := by
  unfold advance
  change (if p.env.gas < cost ∨ p.env.gas < guard ∨ cpu.stack.length > 1024 then _ else _) = _
  split <;> rfl

theorem host_ite {c : Prop} [Decidable c] {a b : Action} :
    hostAction me bs (if c then a else b) = if c then hostAction me bs a else hostAction me bs b := by
  split <;> rfl

theorem host_copy {source : Bytes} {dst src size : Nat} {rest : List Nat} {mem : Bool} :
    copy (host me bs p) source dst src size rest mem = hostAction me bs (copy p source dst src size rest mem) := by
  unfold copy
  dsimp only
  rw [host_ite,← host_advance]
  rfl

theorem begin_plain (plain : special ((image p)[p.cpu.pc]?.getD 0).toNat = false) :
    beginCall p = .unsupported := by
  unfold beginCall
  change (match parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack with
    | .unsupported => _ | .underflow => _ | .call m => _) = _
  have none_ : parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack = .unsupported := by
    unfold parse
    generalize ((image p)[p.cpu.pc]?.getD 0).toNat = op at *
    split <;> first
      | rfl
      | exact absurd plain (by decide)
  rw [none_]

theorem host_extra (h : Like (image p) bs p.cpu.pc) (plain : special (bs[p.cpu.pc]?.getD 0).toNat = false) :
    extra (host me bs p) = hostAction me bs (extra p) := by
  have here : ((image (host me bs p))[(host me bs p).cpu.pc]?.getD 0) = (image p)[p.cpu.pc]?.getD 0 := by
    rw [host_image]; exact h.op.symm
  rw [← h.op] at plain
  have a : beginCall p = .unsupported := begin_plain plain
  have b : beginCall (host me bs p) = .unsupported := begin_plain (by rw [here]; exact plain)
  unfold extra
  dsimp only
  rw [here,a,b]
  generalize ((image p)[p.cpu.pc]?.getD 0).toNat = op at *
  change (match op, p.cpu.stack with
    | 0x30, stack => _ | 0x31, x::rest => _ | 0x37, dst::off::size::rest => _ | 0x3b, x::rest => _
    | 0x3d, stack => _ | 0x3e, dst::off::size::rest => _ | 0x42, stack => _ | 0x47, stack => _
    | 0x5a, stack => _ | 0x5c, k::rest => _ | 0x5d, k::v::rest => _ | 0x5e, dst::src::size::rest => _
    | 0x31, _ | 0x37, _ | 0x3b, _ | 0x3e, _ | 0x5c, _ | 0x5d, _ | 0x5e, _ => _
    | _, _ => _) = _
  generalize p.cpu.stack = stack
  by_cases known : op ∈ [0x30,0x31,0x37,0x3b,0x3d,0x3e,0x42,0x47,0x5a,0x5c,0x5d,0x5e]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at known
    rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases stack with _ | ⟨a,_ | ⟨b,_ | ⟨c,stack⟩⟩⟩ <;> first
        | rfl
        | exact absurd plain (by decide)
        | exact host_advance (k := p.journal)
        | exact host_advance (k := p.journal.touch _)
        | exact host_copy
        | exact (host_ite.trans (by rw [← host_copy]; rfl)).symm
        | exact (host_ite.trans (by rw [← host_advance]; rfl)).symm
  · split <;> first
      | (simp_all; done)
      | (simp_all; rfl)

variable [Hash]

/-- One instruction that both codes have. -/
theorem host_step (h : Like (image p) bs p.cpu.pc) (plain : special (bs[p.cpu.pc]?.getD 0).toNat = false) :
    step (host me bs p) = hostAction me bs (step p) := by
  unfold step
  rw [host_image]
  change (match EVM.Storage.step bs (Pure.input p.env) (context p.journal p.env) p.cpu
      (project p.journal p.env.owner) with
    | .next cost guard b s => _ | .halt cost reverted data => _ | .exception => _ | .unsupported => _) = _
  rw [storage_like h plain]
  generalize EVM.Storage.step bs (Pure.input p.env) (context p.journal p.env) p.cpu
    (project p.journal p.env.owner) = act
  cases act with
  | next cost guard b s => exact host_advance (k := patch p.journal p.env.owner s)
  | halt cost reverted data =>
    change (if p.env.gas < cost then _ else _) = hostAction me bs (if p.env.gas < cost then _ else _)
    split <;> rfl
  | exception => rfl
  | unsupported => exact host_extra h plain

/-! ### Where the next instruction stands -/

/-- Behind this instruction, or at a destination of a jump. -/
def Lands (bs : Bytes) (pc next : Nat) : Prop :=
  next = pc + 1 + EVM.width (bs[pc]?.getD 0).toNat ∨ next ∈ EVM.jumpdests bs

omit [Hash] in
theorem pure_lands {i : EVM.Input} {f g : EVM.Frame} {c : Nat} (h : EVM.step bs i f = .next c g) :
    Lands bs f.pc g.pc := by
  unfold Lands
  unfold EVM.step at h
  dsimp only at h
  generalize (bs[f.pc]?.getD 0).toNat = op at *
  split at h <;> first
    | contradiction
    | (cases h; exact .inl rfl)
    | (split at h <;> first
        | contradiction
        | (cases h; exact .inl rfl)
        | (cases h; exact .inr (by assumption))
        | (split at h <;> first
            | contradiction
            | (cases h; exact .inr (by assumption))
            | (cases h; exact .inl rfl)
            | skip)
        | skip)
  all_goals
    refine .inl ?_
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; dsimp only; omega)

omit [Hash] in
/-- Every instruction with data is known. -/
theorem pure_open {i : EVM.Input} {f : EVM.Frame} (h : EVM.step bs i f = .unsupported) :
    EVM.width (bs[f.pc]?.getD 0).toNat = 0 := by
  unfold EVM.step at h
  dsimp only at h
  generalize (bs[f.pc]?.getD 0).toNat = op at *
  split at h <;> first
    | contradiction
    | rfl
    | (split at h <;> first
        | contradiction
        | omega
        | (split at h <;> contradiction))

theorem storage_lands {i : EVM.Input} {e : EVM.Storage.Env} {f g : EVM.Frame} {c k : Nat}
    {s t : EVM.Storage.State} (h : EVM.Storage.step bs i e f s = .next c k g t) : Lands bs f.pc g.pc := by
  unfold EVM.Storage.step at h
  cases act : EVM.step bs i f <;> rw [act] at h <;> dsimp only at h
  case next => cases h; exact pure_lands act
  case halt => contradiction
  case exception => contradiction
  case unsupported =>
    refine .inl ?_
    rw [pure_open act]
    unfold EVM.Storage.extra at h
    dsimp only at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; rfl)

theorem step_lands (plain : special ((image p)[p.cpu.pc]?.getD 0).toNat = false) (h : step p = .next q) :
    Lands (image p) p.cpu.pc q.cpu.pc := by
  have moved {cost guard : Nat} {cpu : EVM.Frame} {k : State} {q : Process}
      (h : advance p cost guard cpu k = .next q) : q.cpu.pc = cpu.pc := by
    unfold advance at h
    split at h
    · contradiction
    · cases h; rfl
  have copied {src : Bytes} {dst off size : Nat} {rest : List Nat} {mem : Bool} {q : Process}
      (h : copy p src dst off size rest mem = .next q) : q.cpu.pc = p.cpu.pc + 1 := by
    unfold copy at h
    dsimp only at h
    split at h
    · contradiction
    · exact moved h
  unfold step at h
  cases act : EVM.Storage.step (image p) (Pure.input p.env) (context p.journal p.env) p.cpu
    (project p.journal p.env.owner) <;> rw [act] at h <;> dsimp only at h
  case next => rw [moved h]; exact storage_lands act
  case halt => split at h <;> contradiction
  case exception => contradiction
  case unsupported =>
    refine .inl ?_
    have none_ : EVM.width ((image p)[p.cpu.pc]?.getD 0).toNat = 0 := by
      unfold EVM.Storage.step at act
      cases a : EVM.step (image p) (Pure.input p.env) p.cpu <;> rw [a] at act <;> dsimp only at act
      case unsupported => exact pure_open a
      all_goals contradiction
    rw [none_]
    unfold extra at h
    dsimp only at h
    rw [begin_plain plain] at h
    split at h <;> first
      | contradiction
      | exact moved h
      | exact copied h
      | (split at h <;> first
          | contradiction
          | exact moved h
          | exact copied h)

/-! ### Runs -/

/-- Instructions of one frame, one after the other. -/
inductive Steps : Process → Process → Prop
  | refl (p : Process) : Steps p p
  | next {p q r : Process} (act : step p = .next q) (rest : Steps q r) : Steps p r

theorem Steps.trans (a : Steps p q) (b : Steps q r) : Steps p r := by
  induction a with
  | refl => exact b
  | next act _ ih => exact .next act (ih b)

theorem Steps.eval (a : Steps p q) (j : State) : eval j p = eval j q := by
  induction a with
  | refl => rfl
  | next act _ ih => exact (eval_next act j).trans ih

theorem Steps.image (a : Steps p q) : image q = Execution.image p := by
  induction a with
  | refl => rfl
  | next act _ ih => exact ih.trans (next_image act)

/-- A run ends in one place. -/
theorem Steps.ends {e e' : Exit} {n n' : Nat} (a : Steps p q) (b : Steps p r)
    (x : step q = .halt e n) (y : step r = .halt e' n') : q = r := by
  induction a with
  | refl =>
    cases b with
    | refl => rfl
    | next act => rw [x] at act; contradiction
  | next act _ ih =>
    cases b with
    | refl => rw [y] at act; contradiction
    | next act' rest =>
      rw [act] at act'
      cases act'
      exact ih rest x

/-- The places where instructions start, from `at_` on. -/
def places (bs : Bytes) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, at_ => if at_ < bs.length then at_ :: places bs n (at_ + 1 + EVM.width (bs[at_]?.getD 0).toNat) else []

/-- Both codes are the same at the places `L`, but for the instructions at `stops`. No jump leads to another
    place, and nothing at them looks at the code or enters another one. -/
def twins (R V : Bytes) (L stops : List Nat) : Bool :=
  R.length == V.length && EVM.jumpdests R == EVM.jumpdests V && (EVM.jumpdests V).all L.contains &&
    L.all fun i => stops.contains i ||
      (let op := (V[i]?.getD 0).toNat
       let next := i + 1 + EVM.width op
       R[i]?.getD 0 == V[i]?.getD 0 && !special op && (L.contains next || V.length ≤ next) &&
        EVM.read (EVM.width op) (R.drop (i+1)) == EVM.read (EVM.width op) (V.drop (i+1)))

/-- `pc` is a place where the two codes were compared, or there is no code. -/
def Seen (V : Bytes) (L : List Nat) (pc : Nat) : Prop := pc ∈ L ∨ V.length ≤ pc

/-- What the comparison says about a process that is not at a stop. -/
theorem twins_here {L stops : List Nat} (same : twins R V L stops = true) (img : image p = R) (seen : Seen V L p.cpu.pc)
    (on : ¬ (p.cpu.pc ∈ stops ∧ p.cpu.pc ∈ L)) :
    step (host me V p) = hostAction me V (step p) ∧ special ((image p)[p.cpu.pc]?.getD 0).toNat = false ∧
      Like (image p) V p.cpu.pc ∧ ∀ q, step p = .next q → Seen V L q.cpu.pc := by
  simp only [twins,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem,
    decide_eq_true_eq,Bool.not_eq_true'] at same
  obtain ⟨⟨⟨length,dests⟩,known⟩,each⟩ := same
  have facts : Like (image p) V p.cpu.pc ∧ special (V[p.cpu.pc]?.getD 0).toNat = false ∧
      Seen V L (p.cpu.pc + 1 + EVM.width (V[p.cpu.pc]?.getD 0).toNat) := by
    rw [img]
    rcases seen with m | out
    · rcases each _ m with e | ⟨⟨⟨op,plain⟩,next⟩,data⟩
      · exact absurd ⟨e,m⟩ on
      · exact ⟨⟨op,data,length,dests⟩,plain,next⟩
    · have a : V[p.cpu.pc]? = none := List.getElem?_eq_none out
      have b : R[p.cpu.pc]? = none := List.getElem?_eq_none (length ▸ out)
      rw [a]
      exact ⟨⟨by rw [a,b],by rw [a]; rfl,length,dests⟩,rfl,.inr (Nat.le_trans out (by omega))⟩
  obtain ⟨like,plain,next⟩ := facts
  have plain' : special ((image p)[p.cpu.pc]?.getD 0).toNat = false := by rw [like.op]; exact plain
  refine ⟨host_step like plain,plain',like,fun q act => ?_⟩
  rcases step_lands plain' act with e | m
  · rw [e,like.op]; exact next
  · exact .inl (known _ (like.dests ▸ m))

/-- Both processes go the same way until the frame ends or arrives at a stop. -/
theorem twin_walk {L stops : List Nat} (same : twins R V L stops = true) (img : image p = R)
    (seen : Seen V L p.cpu.pc) : ∃ q, Steps p q ∧ Steps (host me V p) (host me V q) ∧
      ((q.cpu.pc ∈ stops ∧ q.cpu.pc ∈ L) ∨ (∃ e left, step q = .halt e left ∧ step (host me V q) = .halt e left) ∨
        step q = .unsupported ∧ step (host me V q) = .unsupported) := by
  generalize size : p.env.gas = n
  induction n using Nat.strongRecOn generalizing p with
  | _ n ih =>
    by_cases here : p.cpu.pc ∈ stops ∧ p.cpu.pc ∈ L
    · exact ⟨p,.refl _,.refl _,.inl here⟩
    obtain ⟨both,plain,_,next⟩ := twins_here (me := me) same img seen here
    cases act : step p with
    | next q =>
      rw [act] at both
      obtain ⟨r,a,b,done⟩ := ih q.env.gas (size ▸ next_lt act) ((next_image act).trans img) (next q act) rfl
      exact ⟨r,.next act a,.next both b,done⟩
    | halt e left => rw [act] at both; exact ⟨p,.refl _,.refl _,.inr (.inl ⟨e,left,act,both⟩)⟩
    | unsupported => rw [act] at both; exact ⟨p,.refl _,.refl _,.inr (.inr ⟨act,both⟩)⟩
    | enter t =>
      have none_ := begin_plain plain
      rw [entered_step act] at none_
      contradiction

/-- STOP and REVERT end a frame, whatever the stack is. -/
theorem ends_here (h : (image p)[p.cpu.pc]?.getD 0 = 0 ∨ (image p)[p.cpu.pc]?.getD 0 = 0xfd) :
    ∃ e left, step p = .halt e left := by
  obtain ⟨env,⟨pc,stack,mem⟩,j,ret,seen⟩ := p
  unfold step EVM.Storage.step EVM.step
  dsimp only at h ⊢
  rcases h with e | e <;> rw [e]
  · exact ⟨_,_,ite_eq_right (Nat.not_lt_zero _)⟩
  · rcases stack with _ | ⟨x,_ | ⟨y,st⟩⟩
    · exact ⟨_,_,rfl⟩
    · exact ⟨_,_,rfl⟩
    · change ∃ e left, (if env.gas < _ then Action.halt .exception 0 else Action.halt _ _) = _
      split <;> exact ⟨_,_,rfl⟩

/-- The second code hashes nothing that the first one does not. At a stop it ends. -/
theorem twin_hashed {L stops : List Nat} (same : twins R V L stops = true)
    (ends : ∀ i ∈ stops, V[i]?.getD 0 = 0 ∨ V[i]?.getD 0 = 0xfd) (img : image p = R) (seen : Seen V L p.cpu.pc)
    (j k : State) : ∀ b ∈ Storage.hashed k (host me V p), b ∈ Storage.hashed j p := by
  unfold Storage.hashed
  rw [show (host me V p).env.gas = p.env.gas from rfl]
  generalize p.env.gas + 1 = n
  induction n generalizing p with
  | zero => intro b m; cases m
  | succ n ih =>
    intro b m
    rw [Storage.follow,Storage.Game.asked_bind,Storage.move_asked,Storage.move_eval,List.mem_append] at m ⊢
    by_cases here : p.cpu.pc ∈ stops ∧ p.cpu.pc ∈ L
    · have none_ : Storage.question (host me V p) = none := by
        unfold Storage.question
        rw [host_image]
        change (match (V[p.cpu.pc]?.getD 0).toNat, p.cpu.stack with
          | 0x20, off::n::_ => _ | _, _ => none) = none
        rcases ends _ here.1 with e | e <;> rw [e] <;> rfl
      have stop : (∃ e left, step (host me V p) = .halt e left) := ends_here (by rw [host_image]; exact ends _ here.1)
      obtain ⟨e,left,stop⟩ := stop
      rw [none_,stop] at m
      rcases m with m | m <;> cases m
    · obtain ⟨both,plain,like,next⟩ := twins_here (me := me) same img seen here
      have ask : Storage.question (host me V p) = Storage.question p := by
        unfold Storage.question
        rw [host_image,like.op]
        rfl
      rw [ask,both] at m
      refine m.imp id fun m => ?_
      cases act : step p with
      | next q =>
        rw [act] at m
        exact ih ((next_image act).trans img) (next q act) b m
      | halt e left => rw [act] at m; cases m
      | unsupported => rw [act] at m; cases m
      | enter t =>
        have none_ := begin_plain plain
        rw [entered_step act] at none_
        contradiction

omit [Hash] in
theorem host_close {j : State} {e : Exit} {left : Nat} : close (install me bs j) (host me bs p) e left =
    {close j p e left with pending := install me bs (close j p e left).pending} := by
  unfold close
  dsimp only
  split <;> rfl

end Hence.Core.Sound
