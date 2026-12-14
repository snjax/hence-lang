import FormalEVM.Flash.Asset

namespace FormalEVM.Flash.Loan
open World World.Execution World.Calls
open DSL.Examples.Token (bal supply)
set_option maxRecDepth 12000
set_option maxHeartbeats 650000

variable {a : Address} {p : Process} {n b x : Nat}

theorem revertOne {m : Bytes} (installed : image p = code)
    (cpu : p.cpu = ⟨72,[x],m⟩) : V1.Abort p := by
  let q := next p 5 ⟨75,[0,0,x],m⟩ p.journal
  have a : Straight p 5 q := Straight.unchanged (by
    rw [installed,cpu]; exact Block.denyOne _ _ _ _ _)
  rcases V1.aborted a with abort|path
  · exact abort
  have stop := halt_pure (p := q) (revert := true) (cost := 0) (data := []) (by
    rw [show image q = code from installed]
    change EVM.Action.halt 0 true (EVM.slice m 0 0) = _
    simp [EVM.slice]) (Nat.zero_le _)
  exact ⟨.reverted [],q.env.gas,q.observations,.inr rfl,fun entry =>
    path entry _ (halt stop entry)⟩

theorem firstExact (installed : image p = code) (cpu : p.cpu = ⟨59,[],[]⟩)
    (amount : arg (Pure.input p.env) 36 = n) :
    (V1.Abort p ∧ (p.env.gas < 89 ∨ n = 0)) ∨ n ≠ 0 ∧ Path p ((cash n).atCall (move p 89 p.journal)) := by
  let q := next p 11 ⟨165,[],[]⟩ p.journal
  let r := next q 26 ⟨if n = 0 then 72 else 174,[n],[]⟩ q.journal
  have jump : Straight p 11 q := Straight.unchanged (by
    rw [cpu,installed]; exact Block.jump _ _ _)
  have positive : Straight q 26 r := Straight.unchanged (by
    rw [show image q = code from installed]
    have h := Block.principal (Pure.input p.env) (context p.journal p.env)
      (project p.journal p.env.owner)
    unfold arg at amount
    rw [amount] at h
    exact h)
  by_cases low : p.env.gas < 11 + 26
  · exact .inl ⟨.exception ((jump.trans positive).low low),.inl (by omega)⟩
  have path := (jump.trans positive).path (Nat.le_of_not_gt low)
  by_cases nz : n = 0
  · exact .inl ⟨((revertOne (p := r) (x := n) (m := []) installed (by
      simp [r,next,nz])).prev path),.inr nz⟩
  let t := next r 50 (cash n).gasFrame p.journal
  have packet : Straight r 50 t := Straight.unchanged (by
    rw [show image r = code from installed,
      show r.cpu = ⟨174,[n],[]⟩ by simp [r,next,nz]]
    have h := Block.cash (Pure.input p.env) (context p.journal p.env)
      (project p.journal p.env.owner) n
    rw [show EVM.read 4 (code.drop 179) = 0x70a08231 by decide +kernel] at h
    exact h)
  have gas := (cash n).gas t installed rfl
  have all : Straight p 89 ((cash n).atCall (move p 89 p.journal)) := by
    simpa only [q,r,t,next,Outbound.atCall,move,Nat.sub_sub] using
      (((jump.trans positive).trans packet).trans gas)
  by_cases low : p.env.gas < 89
  · exact .inl ⟨.exception (all.low low),.inl low⟩
  exact .inr ⟨nz,all.path (Nat.le_of_not_gt low)⟩

theorem first (installed : image p = code) (cpu : p.cpu = ⟨59,[],[]⟩)
    (amount : arg (Pure.input p.env) 36 = n) :
    V1.Abort p ∨ n ≠ 0 ∧ Path p ((cash n).atCall (move p 89 p.journal)) := by
  exact (firstExact installed cpu amount).imp_left And.left

theorem dueFits (limit : b ≤ supply) (ok : n ≤ b) : b + fee n < EVM.modulus := by
  unfold fee EVM.modulus
  unfold supply at limit
  omega

theorem offerExact (installed : image p = code) (cpu : p.cpu = ⟨211,[],(cash n).output b⟩)
    (addr : arg (Pure.input p.env) 4 = a.val) (amount : arg (Pure.input p.env) 36 = n)
    (limit : b ≤ supply) :
    (V1.Abort p ∧ (p.env.gas < 147 ∨ n > b)) ∨ n ≤ b ∧
      Path p ((send a n (b+fee n)).atCall (move p 147 p.journal)) := by
  let q := next p 48 ⟨if n > b then 72 else 228,[],(cash n).output b⟩ p.journal
  have word : b < EVM.modulus := Nat.lt_of_le_of_lt limit (by decide)
  have test : Straight p 48 q := Straight.unchanged (by
    rw [cpu,installed]
    have h := Block.enough (Pure.input p.env) (context p.journal p.env)
      (project p.journal p.env.owner) b n word
    unfold arg at amount
    rw [amount] at h
    have route := Block.cashRoute (Pure.input p.env) (context p.journal p.env)
      (project p.journal p.env.owner) b n
    simp [EVM.words] at route
    exact EVM.Storage.join route h)
  by_cases low : p.env.gas < 48
  · exact .inl ⟨.exception (test.low low),.inl (by omega)⟩
  have path := test.path (Nat.le_of_not_gt low)
  by_cases big : n > b
  · exact .inl ⟨((revertEmpty (p := q) (mem := (cash n).output b) installed (by
      simp [q,next,big])).prev path),.inr big⟩
  have ok := Nat.le_of_not_gt big
  let c := send a n (b+fee n)
  let r := next q 97 c.gasFrame p.journal
  have packet : Straight q 97 r := Straight.unchanged (by
    rw [show image q = code from installed,
      show q.cpu = ⟨228,[],(cash n).output b⟩ by simp [q,next,big]]
    have h := Block.offer (Pure.input p.env) (context p.journal p.env)
      (project p.journal p.env.owner) b n word
    unfold arg at addr amount
    have fw := feeWord (Nat.lt_of_le_of_lt ok word)
    have dw := dueFits limit ok
    unfold fee at fw dw
    rw [addr,amount,show EVM.read 4 (code.drop 249) = 0xa9059cbb by decide +kernel,
      Nat.mod_eq_of_lt fw,Nat.mod_eq_of_lt dw] at h
    exact h)
  have gas := c.gas r installed rfl
  have all : Straight p 147 (c.atCall (move p 147 p.journal)) := by
    simpa only [q,r,next,Outbound.atCall,move,Nat.sub_sub] using
      ((test.trans packet).trans gas)
  by_cases low : p.env.gas < 147
  · exact .inl ⟨.exception (all.low low),.inl low⟩
  exact .inr ⟨ok,all.path (Nat.le_of_not_gt low)⟩

theorem offer (installed : image p = code) (cpu : p.cpu = ⟨211,[],(cash n).output b⟩)
    (addr : arg (Pure.input p.env) 4 = a.val) (amount : arg (Pure.input p.env) 36 = n)
    (limit : b ≤ supply) :
    V1.Abort p ∨ n ≤ b ∧
      Path p ((send a n (b+fee n)).atCall (move p 147 p.journal)) := by
  exact (offerExact (a := a) installed cpu addr amount limit).imp_left And.left

variable {k : Token.Scope} {s : DSL.State} {j : State} {f : Frame}

def primed (j : State) (f : Frame) : Process :=
  move (beginBody j f .loan) 89 (writeTransient j f.owner 0 closed)

def lending (j : State) (f : Frame) (n : Nat) (x : Outcome) : Process :=
  let p := (cash n).after (primed j f) x
  move p 147 p.journal

def owed (s : DSL.State) (n : Nat) := s (bal 256) + fee n

def recipient (s : DSL.State) (j : State) (f : Frame) (a : Address) (n : Nat)
    (x y : Outcome) := (send a n (owed s n)).after (lending j f n x) y

structure Funded (k : Token.Scope) (s : DSL.State) (j : State) (f : Frame) (a : Address)
    (n : Nat) (p : Process) : Prop where
  positive : n ≠ 0
  enough : n ≤ s (bal 256)
  representable : owed s n < EVM.modulus
  prefixCalls : ∃ x y t events,
    Read (cash n) k s (primed j f) x ∧
    Sent k s (lending j f n x) a n (owed s n) y t events ∧
    p = recipient s j f a n x y
  current : p.journal.ledger.state.current f.owner = j.ledger.state.current f.owner
  owner : p.env.owner = f.owner
  codeAt : p.env.codeAt = f.codeAt
  mutable : p.env.readOnly = false
  program : image p = code
  argument : arg (Pure.input p.env) 4 = a.val
  path : Path (start j f) ((hook a n (owed s n)).atCall (opened a p))


theorem wireCash (n : Nat) (p : Process) :
    Pure.input ((cash n).child p) = account := rfl

theorem wireReceived (n due : Nat) (p : Process) :
    Pure.input ((received n due).child p) = account := rfl

theorem Checked.program {c : Outbound} {x : Outcome}
    (h : Checked c k s p x) (installed : image p = code) :
    image (c.after p x) = code := by
  rw [image,h.installed]; exact installed

theorem returnedCPU {c : Outbound} {x : Outcome} {pc v : Nat}
    (h : c.site.after = pc) (ok : Outbound.value x = v) :
    (c.after p x).cpu = ⟨pc,[],c.output v⟩ := by rw [←h,←ok]; rfl


structure FrameOf (p : Process) (f : Frame) : Prop where
  owner : p.env.owner = f.owner
  codeAt : p.env.codeAt = f.codeAt
  mutable : p.env.readOnly = false
  input : Pure.input p.env = Pure.input f

theorem FrameOf.address (h : FrameOf p f) (pool : f.owner.val = 256) :
    p.env.owner.val = 256 := by rw [h.owner,pool]

theorem FrameOf.arg (h : FrameOf p f) {offset x : Nat}
    (a : Flash.arg (Pure.input f) offset = x) : Flash.arg (Pure.input p.env) offset = x :=
  h.input.symm ▸ a

theorem FrameOf.after (h : FrameOf p f) (c : Outbound) (x : Outcome) :
    FrameOf (c.after p x) f :=
  ⟨h.owner,h.codeAt,h.mutable,h.input⟩

theorem FrameOf.move (h : FrameOf p f) (cost : Nat) :
    FrameOf (Loan.move p cost p.journal) f :=
  ⟨h.owner,h.codeAt,h.mutable,h.input⟩

theorem fund (installed : j.ledger.code f.codeAt = code)
    (ok : Allowed (phaseWord j f) f .loan)
    (pool : f.owner.val = 256) (asset : Asset k s j)
    (addr : arg (Pure.input f) 4 = a.val) (amount : arg (Pure.input f) 36 = n)
    (layout : Token.Move.Layout k 256 a.val) :
    V1.Abort (start j f) ∨ ∃ p, Funded k s j f a n p := by
  have rw : f.readOnly = false := ok.2.2.resolve_left (by decide)
  have word : n < EVM.modulus := amount ▸ EVM.read_lt 32 _
  rcases V1.aborted (enter installed ok) with stop|lock
  · exact .inl stop
  rcases first (p := beginBody j f .loan) installed rfl amount with stop|⟨nz,one⟩
  · exact .inl (stop.prev lock)
  have path₁ : Path (start j f) ((cash n).atCall (primed j f)) := lock.trans one
  rcases query (c := cash n) (p := primed j f) installed (asset.move rfl rfl) rfl (wireCash _ _)
      with stop|⟨x,info⟩
  · exact .inl (stop.prev path₁)
  have primedFrame : FrameOf (primed j f) f := ⟨rfl,rfl,rw,rfl⟩
  let q := (cash n).after (primed j f) x
  have qFrame := primedFrame.after (cash n) x
  have path₂ := path₁.trans info.checked.2.2
  have qCode := info.checked.program installed
  have qCPU : q.cpu = ⟨211,[],(cash n).output (s (bal 256))⟩ :=
    returnedCPU rfl info.amount
  rcases offer (n := n) (a := a) qCode qCPU (qFrame.arg addr) (qFrame.arg amount) asset.bound with stop|⟨limit,two⟩
  · exact .inl (stop.prev path₂)
  have path₃ := path₂.trans two
  let c := send a n (owed s n)
  let u := lending j f n x
  have uFrame : FrameOf u f := qFrame.move 147
  rcases disburse (p := u) (due := owed s n) qCode info.asset (uFrame.address pool)
      uFrame.mutable word layout with
    stop|⟨y,t,events,sent⟩
  · exact .inl (stop.prev path₃)
  let out := recipient s j f a n x y
  have outFrame := uFrame.after c y
  have path₄ : Path (start j f) out := path₃.trans sent.checked.2.2
  have outCode := sent.checked.program qCode
  have outCPU : out.cpu = ⟨294,[],c.output 1⟩ :=
    returnedCPU (c := c) (p := u) (x := y) rfl (sent.checked.2.1.2.2 rfl)
  rcases V1.aborted (expose (a := a) (n := n) (due := owed s n) outCode outFrame.mutable outCPU
      (outFrame.arg addr) (outFrame.arg amount)
      sent.nonzero word) with stop|ready
  · exact .inl (stop.prev path₄)
  refine .inr ⟨out,nz,limit,dueFits asset.bound limit,⟨x,y,t,events,info,sent,rfl⟩,
    ?_,outFrame.owner,outFrame.codeAt,outFrame.mutable,outCode,outFrame.arg addr,path₄.trans ready⟩
  have other : f.owner ≠ c.target := by
    intro bad
    rw [bad] at pool
    exact (by decide : (30:Address).val ≠ 256) pool
  exact (sent.checked.outside other).trans (congrFun info.current f.owner)

end FormalEVM.Flash.Loan
