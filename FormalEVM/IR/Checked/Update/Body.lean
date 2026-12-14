import FormalEVM.IR.Checked.Update.Slots
import FormalEVM.IR.Checked.Pipeline.Outputs
import FormalEVM.IR.Checked.Contract

/-! A checked method on storage. The abstract input is a snapshot in declaration
    order, the ambient timestamp (if used) and the arguments in ABI order.
    Bytecode can use any distinct physical keys. The body is relocatable and
    all reads precede all writes. Failure paths restore the full checkpoint. -/
namespace FormalEVM.DSL.Checked.Update

def signature (s : Update) : DSL.Signature :=
  ⟨s.method,List.replicate s.names.length .uint,.uint,if s.viewOnly then .view else .nonpayable⟩

def abi (s : Update) : DSL.Interface := {functions := [s.signature]}

def selector (s : Update) := EVM.methodID s.signature.canonical

end FormalEVM.DSL.Checked.Update

namespace FormalEVM.IR.Checked.Update
open EVM IR.Region
open DSL.Checked (Update)
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

structure Plan where
  keys : List Nat
  pipe : Pipeline.Plan

def writes (d : Update) (p : Plan) := d.indices.map fun i => p.keys[i]?.getD 0

def width (d : Update) := d.fields.length + (if d.timed then 1 else 0) + d.names.length

def valid (d : Update) (p : Plan) : Prop :=
  p.keys.length = d.fields.length ∧ p.keys.Nodup ∧
  (∀ k ∈ p.keys, k < 65536) ∧ (∀ k ∈ d.indices, k < p.keys.length) ∧
  (writes d p).length ≤ 16 ∧ width d ≤ 16

instance (d : Update) (p : Plan) : Decidable (valid d p) := by
  unfold valid
  infer_instance

def beginPC (p : Plan) (pc : Nat) := Slots.endPC pc p.keys.reverse
def savePC (p : Plan) (pc reject : Nat) :=
  Pipeline.Outputs.stop reject p.pipe.result (beginPC p pc) p.pipe.links

def exit (c : Bytes) (pc ret : Nat) :=
  sees c pc [.op 0x90,.op 0x56] && label c ret &&
  sees c (ret+1) [.op 0x5f,.op 0x52,.lit 1 32,.op 0x5f,.op 0xf3]

def block (c : Bytes) (d : Update) (p : Plan) (pc reject ret : Nat) :=
  decide (valid d p) && Slots.sequence c 0x54 pc p.keys.reverse &&
  Pipeline.Outputs.chain c reject d.outputs p.pipe.result (beginPC p pc) (width d)
    d.stages p.pipe.links &&
  Slots.sequence c 0x55 (savePC p pc reject) (writes d p) &&
  exit c (Slots.endPC (savePC p pc reject) (writes d p)) ret && Region.reject c reject

def env (d : Update) (time : Nat) (args : List Nat) :=
  (if d.timed then [time] else []) ++ args

def frame (d : Update) (time : Nat) (args : List Nat) (pc ret : Nat) : Frame :=
  ⟨pc,env d time args ++ [ret],[]⟩

def fee (d : Update) (p : Plan) (pc reject : Nat) (s : Storage.State)
    (time : Nat) (args : List Nat) :=
  Slots.readCost s p.keys.reverse + Pipeline.Outputs.fee reject p.pipe.result (beginPC p pc)
    d.stages p.pipe.links (p.keys.map s.current ++ env d time args)

def denied (s : Storage.State) (cost gas : Nat) : Storage.Outcome :=
  if gas < cost+5 then (.exception,s) else (.done true [] (gas-(cost+5)),s)

def settle (s : Storage.State) (e : Storage.Env) (keys writes : List Nat)
    (fee gas : Nat) (ys : List Nat) : Storage.Outcome :=
  if e.static = true ∧ writes ≠ [] then (.exception,s) else
  let store := Slots.commit e (Slots.warm s keys.reverse) writes (ys.take writes.length)
  let v := ys[writes.length]?.getD 0
  let cost := fee + store.cost + 25
  let need := max (fee + store.need) cost
  if gas < need then (.exception,s) else (.done false (write 32 v) (gas-cost),store.post)

def result (d : Update) (p : Plan) (pc reject : Nat) (s : Storage.State)
    (e : Storage.Env) (time : Nat) (args : List Nat) (gas : Nat) : Storage.Outcome :=
  let cost := fee d p pc reject s time args
  match d.eval (p.keys.map s.current) time args with
  | none => denied s cost gas
  | some ys => settle s e p.keys (writes d p) cost gas ys

variable {d : Update} {p : Plan} {s : Storage.State} {e : Storage.Env}
  {c : Bytes} {i : Input} {pc ret reject cost v time : Nat} {origin : Frame}
  {xs args : List Nat}

theorem refusal {t : Storage.State} (ok : Region.reject c reject = true)
    (path : Storage.Plain c i e origin s cost ⟨reject,xs,[]⟩ t) (room : xs.length ≤ 1022)
    (gas : Nat) :
    Storage.drive c i e s (gas+1) gas origin s = denied s cost gas := by
  simp only [Region.reject,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,b,d,f,_⟩,_⟩ := ok
  have trail : Path c i ⟨reject,xs,[]⟩ 5 ⟨reject+3,0::0::xs,[]⟩ := by
    refine Path.first (g:=1) (b:=⟨reject+1,xs,[]⟩) ?_ (by simp;omega) ?_
    · simp only [step,a]
    refine Path.first (g:=2) (b:=⟨reject+2,0::xs,[]⟩) ?_ (by simp;omega) ?_
    · simp only [step,b]
    refine Path.first (g:=2) ?_ (by simp;omega) (.refl _)
    simp only [step,d]
  have stop : step c i ⟨reject+3,0::0::xs,[]⟩ = .halt 0 true [] := by
    simp only [step,f];rfl
  rw [(Storage.join path (Storage.Path.ofPure trail)).terminal (Storage.step_halt stop)
    (Nat.lt_succ_self _),Nat.add_zero,Nat.max_self]
  rfl

theorem reply (ok : exit c pc ret = true) :
    ∃ f, Path c i ⟨pc,[v,ret],[]⟩ 25 f ∧ step c i f = .halt 0 false (write 32 v) := by
  simp only [exit,Bool.and_eq_true] at ok
  obtain ⟨⟨swap,l⟩,send⟩ := ok
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at swap
  obtain ⟨a,b,_⟩ := swap
  have first : Path c i ⟨pc,[v,ret],[]⟩ 11 ⟨ret,[v],[]⟩ := by
    refine Path.first (g:=3) ?_ (by simp) (jump (by simp) b (label.valid l))
    simp only [step,a];rfl
  obtain ⟨path,stop⟩ := sendWithTail (tail:=[]) (i:=i) (v:=v) (by simp) send
  exact ⟨_,first.trans ((label.path l (by simp)).trans path),stop⟩

theorem complete {keys ws vs : List Nat}
    (path : Storage.Plain c i e origin s cost ⟨pc,(vs++[v])++[ret],[]⟩
      (Slots.warm s keys.reverse))
    (store : Slots.sequence c 0x55 pc ws = true) (last : exit c (Slots.endPC pc ws) ret = true)
    (count : vs.length = ws.length) (room : ws.length ≤ 16) (gas : Nat) :
    Storage.drive c i e s (gas+1) gas origin s = settle s e keys ws cost gas (vs++[v]) := by
  rw [List.append_assoc] at path
  unfold settle
  split
  next st =>
    obtain ⟨bad,ne⟩ := st
    obtain _|⟨k,ks⟩ := ws
    · contradiction
    obtain _|⟨x,ys⟩ := vs
    · simp at count
    obtain ⟨f,h,err⟩ := Slots.static (s:=Slots.warm s keys.reverse)
      (i:=i) (mem:=[]) (v:=x) (xs:=ys++([v]++[ret])) store bad
      (by simp at room count ⊢;omega)
    exact (ReachedFrom.start (Storage.join path h) (Nat.le_refl _)).fail err gas
  next rw =>
    have can : e.static = false ∨ ws = [] := by
      by_cases h : ws = []
      · exact .inr h
      · exact .inl (Bool.eq_false_iff.mpr fun b => rw ⟨b,h⟩)
    have done := path.trans (Slots.store (tail:=[v]++[ret]) store count (by simp;omega) can)
    obtain ⟨f,h,endp⟩ := reply (i:=i) (v:=v) last
    have all := done.trans (Storage.Path.ofPure h)
    have need := all.cost_le_need
    rw [all.terminal (Storage.step_halt endp) (Nat.lt_succ_self _),Nat.add_zero,
      Nat.max_eq_left need, Nat.max_eq_right (Nat.le_add_right cost _)]
    rw [← count]
    simp

private theorem splitLast {ys : List Nat} {n : Nat} (h : ys.length = n+1) :
    ∃ vs v, ys = vs ++ [v] ∧ vs.length = n := by
  induction n generalizing ys with
  | zero =>
    obtain _|⟨v,vs⟩ := ys
    · simp at h
    simp at h
    exact ⟨[],v,by simp [h],rfl⟩
  | succ n ih =>
    obtain _|⟨v,vs⟩ := ys
    · simp at h
    obtain ⟨ws,w,eq,len⟩ := ih (ys:=vs) (by simp at h;omega)
    exact ⟨v::ws,w,by simp [eq],by simp [len]⟩

theorem sound (ok : block c d p pc reject ret = true)
    (count : args.length = d.names.length) (inputs : Words args)
    (clock : time < modulus) (slots : Words (p.keys.map s.current))
    (gas : Nat) :
    Storage.drive c i e s (gas+1) gas (frame d time args pc ret) s =
      result d p pc reject s e time args gas := by
  simp only [block,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨cert,loads⟩,chain⟩,store⟩,last⟩,deny⟩ := ok
  obtain ⟨len,_,_,_,small,room⟩ := cert
  have limits : (p.keys.map s.current ++ env d time args).length = width d := by
    simp [env,width,len,count]
    split <;> simp <;> omega
  have words : Words (p.keys.map s.current ++ env d time args) := by
    intro x hx
    rcases List.mem_append.mp hx with hs|he
    · exact slots x hs
    rcases List.mem_append.mp he with ht|ha
    · split at ht <;> simp at ht
      exact ht.symm ▸ clock
    exact inputs x ha
  have fromSlots := Slots.load (s:=s) (i:=i) (mem:=[]) (e:=e)
    (xs:=env d time args ++ [ret]) loads (by simp at limits ⊢;omega)
  rw [List.reverse_reverse,← List.append_assoc] at fromSlots
  have body := Pipeline.Outputs.sound (i:=i) (m:=[]) (tail:=[ret])
    chain limits words (by simp)
  rw [show p.keys.map s.current ++ env d time args =
      p.keys.map s.current ++ (if d.timed then [time] else []) ++ args
      from (List.append_assoc ..).symm] at body
  unfold result fee
  rw [show p.keys.map s.current ++ env d time args =
      p.keys.map s.current ++ (if d.timed then [time] else []) ++ args
      from (List.append_assoc ..).symm] at fromSlots ⊢
  unfold DSL.Checked.Update.eval
  cases run : DSL.Checked.Update.run _ _ _ with
  | none =>
    rw [run] at body
    obtain ⟨xs,n,path⟩ := body
    exact refusal deny (Storage.join fromSlots (Storage.Path.ofPure path)) n gas
  | some ys =>
    rw [run] at body
    have len : ys.length = (writes d p).length + 1 := by
      rw [Pipeline.Outputs.length run]
      simp [DSL.Checked.Update.outputs,writes,DSL.Checked.Update.indices]
    obtain ⟨vs,v,rfl,n⟩ := splitLast len
    exact complete (Storage.join fromSlots (Storage.Path.ofPure body.2)) store last n small gas

theorem supported : (result d p pc reject s e time args cost).1 ≠ .unsupported := by
  unfold result
  dsimp only
  split
  · unfold denied;split <;> simp
  · unfold settle
    split
    · simp
    dsimp only
    split <;> simp

end FormalEVM.IR.Checked.Update
