import FormalEVM.Proof.LibraryClient
import FormalEVM.IR.Guard

/-! One externally installed, certified binary library, any sublist of its
methods in any order. All accepted selectors share a single call site. -/
namespace FormalEVM.Proof.LibraryRouter
open World World.Execution IR.Region
open Steps (push1 push20 conditional)
open LibraryClient (refuse)
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

def send (c : Bytes) (pc : Nat) (a : Address) : Bool :=
  sees c pc [.op 0x50,.lit 1 68,.op 0x5f,.op 0x5f,.op 0x37,
    .lit 1 32,.op 0x5f,.lit 1 68,.op 0x5f,.lit 20 a.val,.op 0x5a] &&
  decide (c[pc+34]? = some 0xfa)

def resume (c : Bytes) (pc bad : Nat) : Bool :=
  sees c pc [.op 0x15,.lit 2 bad,.op 0x57,.lit 1 32,.op 0x5f,.op 0xf3]

def check (c : Bytes) (a : Address) (rows : List LibraryABI.Row) (bad : Nat) :=
  header c && dispatch LibraryABI.Row.id (fun _ => bad+4) c bad 5 rows &&
  reject c bad && IR.Region.gate c (bad+4) 68 bad && send c (bad+15) a &&
  resume c (bad+15+35) bad

variable {c : Bytes} {a : Address} {bad pc : Nat} {j : State} {f : Frame} {p : Process}

theorem denied {cost : Nat} {xs : List Nat} {m : Bytes} (rejected : reject c bad = true)
    (loaded : image p = c)
    (path : EVM.Path c (Pure.input p.env) p.cpu cost ⟨bad,xs,m⟩) (room : xs.length ≤ 1022) :
    eval j p = some (refuse j p.env.gas (cost+5) p.observations) := by
  simp only [reject,sees,Bool.and_eq_true,decide_eq_true_eq] at rejected
  obtain ⟨⟨a,b,d,e,_⟩,_⟩ := rejected
  have deny : Gate.Deny c bad := ⟨a,b,d,e⟩
  have h := path.trans (deny.path _ xs m room)
  rw [← loaded] at h
  have s := Straight.plain (p := p) h
  unfold refuse
  split
  next low => exact s.low low j
  next enough =>
    let q := next p (cost+5) ⟨bad+3,0::0::xs,m⟩ p.journal
    have stop : EVM.step (image q) (Pure.input q.env) q.cpu = .halt 0 true [] := by
      rw [show image q = c from loaded]
      change EVM.step c _ ⟨bad+3,0::0::xs,m⟩ = _
      simp only [EVM.step,e]
      rfl
    exact s.path (by omega) j _ (Execution.halt (halt_pure stop (Nat.zero_le _)) j)

def pending (j : State) (f : Frame) (a : Address) (pc fee : Nat) : Process :=
  { env := {f with gas := f.gas - fee}, journal := j
    cpu := ⟨pc+34,[f.gas-fee,a.val,0,68,0,32],LibraryCall.mem f.data⟩ }

theorem prepare {cost x : Nat} (body : send c pc a = true) (loaded : j.ledger.code f.codeAt = c)
    (path : EVM.Path c (Pure.input f) {} cost ⟨pc,[x],[]⟩) :
    Straight (Execution.start j f) (cost+45) (pending j f a pc (cost+45)) := by
  simp only [send,sees,Bool.and_eq_true,decide_eq_true_eq] at body
  obtain ⟨⟨pop,⟨n,v⟩,z,y,d,⟨u,l⟩,w,⟨o,k⟩,s,⟨g,t⟩,gas,_⟩,_⟩ := body
  have first : EVM.Path (image (Execution.start j f)) (Pure.input f) {} (cost+9)
      ⟨pc+5,[0,0,68],[]⟩ := by
    rw [show image (Execution.start j f) = c from loaded]
    refine path.trans ?_
    refine EVM.Path.first (g := 2) (b := ⟨pc+1,[],[]⟩) (by simp only [EVM.step,pop]) (by simp) ?_
    refine EVM.Path.first (push1 n v) (by simp) ?_
    refine EVM.Path.first (g := 2) (b := ⟨pc+4,[0,68],[]⟩) (Gate.pushZero z) (by simp) ?_
    exact EVM.Path.first (g := 2) (Gate.pushZero y) (by simp) (.refl _)
  let p := next (Execution.start j f) (cost+9) ⟨pc+5,[0,0,68],[]⟩ j
  let m := LibraryCall.mem f.data
  let q := next p 21 ⟨pc+6,[],m⟩ j
  have copied : Gate.Linear p 21 q := by
    have op : step p = copy p f.data 0 0 68 [] := by
      rw [step,EVM.Storage.step,EVM.step,show image p = c from loaded]
      simp only [show p.cpu.pc = pc+5 by rfl,d]
      change extra p = _
      rw [extra,show image p = c from loaded]
      simp only [show p.cpu.pc = pc+5 by rfl,d]
      rfl
    apply Gate.Linear.step _ (by decide) (by simp)
    rw [op,copy,show p.cpu.memory = [] by rfl]
    split
    next low => rw [Execution.advance,ite_eq_left (.inl low)]
    next => rfl
  have tail : EVM.Path c (Pure.input f) ⟨pc+6,[],m⟩ 13 ⟨pc+33,[a.val,0,68,0,32],m⟩ := by
    refine EVM.Path.first (push1 u l) (by simp) ?_
    refine EVM.Path.first (g := 2) (b := ⟨pc+9,[0,32],m⟩) (Gate.pushZero w) (by simp) ?_
    refine EVM.Path.first (push1 o k) (by simp) ?_
    refine EVM.Path.first (g := 2) (b := ⟨pc+12,[0,68,0,32],m⟩) (Gate.pushZero s) (by simp) ?_
    exact EVM.Path.first (g := 3) (push20 g t) (by simp) (.refl _)
  rw [← loaded] at tail
  have prefixPath := ((Gate.Linear.pure (p := Execution.start j f) first).trans copied).trans
    (Gate.Linear.pure (p := q) tail)
  let r := next q 13 ⟨pc+33,[a.val,0,68,0,32],m⟩ j
  have op : opcode r = 0x5a := by rw [opcode,show image r = c from loaded]; exact gas
  have endPath := prefixPath.straight.trans (Straight.single (step_gas op) (by decide)
      (show 6 ≤ 1024 by decide))
  simp only [q,p,next,Execution.start,Nat.sub_sub] at endPath
  exact endPath

def finish (entry post : State) (gas : Nat) (ok : Bool) (data : Bytes) (seen : List Observation) :
    Outcome :=
  if gas < 21 then ⟨entry,.exception,0,seen⟩ else
  if ok then ⟨post,.returned data,gas-21,seen⟩ else ⟨entry,.reverted [],gas-21,seen⟩

theorem result {m data : Bytes} {ok : Bool}
    (tail : resume c pc bad = true) (failed : reject c bad = true) (loaded : image p = c)
    (atPc : p.cpu = ⟨pc,[if ok then 1 else 0],EVM.put m 0 (data.take 32)⟩)
    (width : ok = true → data.length = 32) :
    eval j p = some (finish j p.journal p.env.gas ok data p.observations) := by
  simp only [resume,sees,Bool.and_eq_true,decide_eq_true_eq] at tail
  obtain ⟨a,⟨b,v⟩,d,⟨f,jj⟩,z,k,_⟩ := tail
  have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp failed).2
  let mem := EVM.put m 0 (data.take 32)
  have h : EVM.Path c (Pure.input p.env) p.cpu 16 ⟨if ok then pc+5 else bad,[],mem⟩ := by
    rw [atPc]
    refine EVM.Path.first (g := 3) (b := ⟨pc+1,[if ok then 0 else 1],mem⟩) ?_ (by simp) ?_
    · cases ok <;> simp only [EVM.step,a] <;> rfl
    refine EVM.Path.first (push2 b v) (by simp) ?_
    refine EVM.Path.first (conditional d valid) (by simp) ?_
    cases ok <;> exact .refl _
  cases ok
  · exact denied failed loaded h (by simp)
  · have path : EVM.Path c (Pure.input p.env) p.cpu 21 ⟨pc+8,[0,32],mem⟩ := by
      refine EVM.Path.trans h (extra := 5) ?_
      refine EVM.Path.first (push1 f jj) (by simp) ?_
      exact EVM.Path.first (g := 2) (Gate.pushZero z) (by simp) (.refl _)
    rw [← loaded] at path
    have s := Straight.plain (p := p) path
    simp only [finish,ite_true]
    split
    next low => exact s.low low j
    next enough =>
      let q := next p 21 ⟨pc+8,[0,32],mem⟩ p.journal
      have stop : EVM.step (image q) (Pure.input q.env) q.cpu = .halt 0 false data := by
        rw [show image q = c from loaded]
        change EVM.step c _ ⟨pc+8,[0,32],mem⟩ = _
        simp only [EVM.step,k]
        change EVM.Action.halt (EVM.expand mem 0 32) false (EVM.slice mem 0 32) = _
        rw [(LibraryClient.echo m _ (width rfl)).1,(LibraryClient.echo m _ (width rfl)).2]
      exact s.path (by omega) j _ (Execution.halt (halt_pure stop (Nat.zero_le _)) j)

variable {lib : DSL.Contract} {init rt : Bytes} {base total : Nat} {early unknown : EVM.Input → Nat}
    {rs selected : List LibraryABI.Row} {r : LibraryABI.Row}

def forward (a : Address) (pc expense : Nat) (r : LibraryABI.Row) (j : State) (f : Frame) : Outcome :=
  let p := pending j f a pc expense
  if f.gas < expense ∨ p.env.gas < LibraryCall.fee p a then ⟨j,.exception,0,[]⟩
  else
    let res := LibraryCall.reply p a f.data (LibraryABI.charge r (Pure.input f))
    finish j (j.touch a) (p.env.gas - res.paid) res.success res.output res.observed

def report (a : Address) (bad : Nat) (rows : List LibraryABI.Row) (j : State) (f : Frame) :=
  let i := Pure.input f
  let cost := 11 + charge LibraryABI.Row.id (sig i) rows
  match lookup LibraryABI.Row.id (sig i) rows with
  | none => refuse j f.gas (cost+5) []
  | some row =>
    if IR.Region.allowed 68 i then forward a (bad+15) (cost+27+45) row j f
    else refuse j f.gas (cost+27+5) []

theorem perform {cost : Nat}
    (body : send c pc a = true) (tail : resume c (pc+35) bad = true) (failed : reject c bad = true)
    (cert : LibraryABI.Certified lib init rt base total early unknown rs) (mem : r ∈ rs)
    (loaded : j.ledger.code f.codeAt = c)
    (native : Calls.precompile a = false) (installed : j.ledger.code a = rt)
    (hit : LibraryClient.accepts r.id (Pure.input f))
    (path : EVM.Path c (Pure.input f) {} cost ⟨pc,[sig (Pure.input f)],[]⟩) :
    eval j (Execution.start j f) = some (forward a pc (cost+45) r j f) := by
  have boot := prepare body loaded path
  let p := pending j f a pc (cost+45)
  have op : (image p)[p.cpu.pc]? = some 0xfa := by
    rw [show image p = c from loaded]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp body).2
  have stk : p.cpu.stack = [p.env.gas,a.val,0,68,0,32] := rfl
  have arg : p.cpu.memory = LibraryCall.mem f.data := rfl
  unfold forward
  dsimp only
  split
  next low =>
    rcases low with low | low
    · exact boot.low low j
    · by_cases enough : f.gas < cost+45
      · exact boot.low enough j
      · exact boot.path (Nat.le_of_not_gt enough) j _ (LibraryCall.short op stk arg low j)
  next paid =>
    have room := Nat.le_of_not_gt (fun h => paid (Or.inl h))
    have fee := Nat.le_of_not_gt (fun h => paid (Or.inr h))
    have sub := LibraryCall.checked cert op stk arg native installed fee
    have bill := LibraryClient.truncate (early := early) (unknown := unknown) (cert.checked r mem)
      (Pure.input f) hit
    change LibraryABI.invoice rs early unknown (LibraryCall.args f.data) = _ at bill
    rw [bill] at sub
    let b := LibraryABI.charge r (Pure.input f)
    let q := LibraryCall.next p a f.data b
    have post : image q = c := loaded
    apply ((boot.path room).trans sub) j
    exact result (p := q) (m := LibraryCall.buffer f.data) (data := (LibraryCall.reply p a f.data b).output)
      (ok := (LibraryCall.reply p a f.data b).success) tail failed post rfl
      (LibraryClient.width p a f.data (Pure.input f))

/-- A caller cannot use a valid but unexposed library selector, even if the
peer is absent or replaced. The refusal has no child observations. -/
theorem closed (h : check c a selected bad = true)
    (ordinary : Calls.precompile f.codeAt = false) (loaded : j.ledger.code f.codeAt = c)
    (miss : lookup LibraryABI.Row.id (sig (Pure.input f)) selected = none) :
    run j f = some (refuse j f.gas
      (11 + charge LibraryABI.Row.id (sig (Pure.input f)) selected + 5) []) := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨head,dispatch⟩,failed⟩,_⟩,_⟩,_⟩ := h
  have start := IR.Region.start LibraryABI.Row.id (fun _ => bad+4) selected (i := Pure.input f) head dispatch
  rw [miss] at start
  apply run_of_path ordinary (Path.refl _)
  exact denied (p := Execution.start j f) failed loaded start (by simp)

theorem execute (h : check c a selected bad = true)
    (cert : LibraryABI.Certified lib init rt base total early unknown rs)
    (subset : ∀ r ∈ selected, r ∈ rs)
    (ordinary : Calls.precompile f.codeAt = false) (loaded : j.ledger.code f.codeAt = c)
    (native : Calls.precompile a = false) (installed : j.ledger.code a = rt) :
    run j f = some (report a bad selected j f) := by
  unfold report
  dsimp only
  split
  next miss => exact closed h ordinary loaded miss
  next r hit =>
    simp only [check,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨head,dispatch⟩,failed⟩,gate⟩,body⟩,tail⟩ := h
    let i := Pure.input f
    have first := IR.Region.start LibraryABI.Row.id (fun _ => bad+4) selected (i := Pure.input f) head dispatch
    rw [hit] at first
    have last := IR.Region.guard (i := i) (x := sig i) gate failed
    have path := first.trans last
    apply run_of_path ordinary (Path.refl _)
    split
    next accepted =>
      rw [ite_eq_left accepted] at path
      have mem : r ∈ selected := List.mem_of_find?_eq_some hit
      have matched := List.find?_some hit
      have eq : sig i = r.id := of_decide_eq_true matched
      exact perform body tail failed cert (subset r mem) loaded native installed ⟨accepted,eq⟩ path
    next deniedInput =>
      rw [ite_eq_right deniedInput] at path
      exact denied (p := Execution.start j f) failed loaded path (by simp)

end FormalEVM.Proof.LibraryRouter
