import FormalEVM.IR.Dispatch
import FormalEVM.IR.WordReturn
import FormalEVM.LP.Meaning

namespace FormalEVM.IR.Ledger.Emit
open EVM Region
open Token (arg)
set_option maxHeartbeats 1700000
set_option maxRecDepth 11000

def tag := LP.topic "Transfer"

def check (c : Bytes) (pc : Nat) :=
  sees c pc [.op 0x90,.op 0x5f,.op 0x52,.lit 32 tag,.lit 1 4,.op 0x35,.op 0x33,
    .op 0x82,.lit 1 32,.op 0x5f,.op 0xa3,.op 0x90,.op 0x5f,.op 0x52,.lit 1 36,.op 0x35,
    .op 0x33,.op 0x90,.op 0x91,.lit 2 266,.op 0x56] && decide (266 ∈ jumpdests c)

variable {c : Bytes} {i : Input} {e : Storage.Env} {st u : Storage.State}
  {pc cap a b n : Nat} {m : Bytes} {xs : List Nat}

private theorem store (swap : (c[pc]?.getD 0).toNat = 0x90)
    (zero : (c[pc+1]?.getD 0).toNat = 0x5f) (op : (c[pc+2]?.getD 0).toNat = 0x52)
    (size : m.length ≤ 32)
    (p : Reached c i e st cap ⟨pc,[a,b],m⟩ u) :
    Reached c i e st (cap+11) ⟨pc+3,[a],write 32 b⟩ u := by
  have pre : Path c i ⟨pc,[a,b],m⟩ 5 ⟨pc+2,[0,b,a],m⟩ := by
    refine Path.first (g := 3) (b := ⟨pc+1,[b,a],m⟩) ?_ (by simp) ?_
    · simp only [step,swap];rfl
    refine Path.first (g := 2) ?_ (by simp) (.refl _)
    simp only [step,zero]
  let cost := 3 + (memCost 32 - memCost m.length)
  have bound : cost ≤ 6 := by
    have : memCost 32 = 3 := by decide
    unfold cost;omega
  have post : Storage.Plain c i e ⟨pc+2,[0,b,a],m⟩ u cost ⟨pc+3,[a],write 32 b⟩ u := by
    refine Storage.one (Storage.mstore op rfl rfl ?_) ⟨?_,by simp⟩
    · change [] ++ write 32 b ++ m.drop 32 = _
      simp [List.drop_eq_nil_of_le size]
    · unfold cost;omega
  exact ((p.fixed (Storage.Path.ofPure pre)).fixed post).relax (by omega)

private theorem pair (push : (c[pc]?.getD 0).toNat = 0x60) (off : read 1 (c.drop (pc+1)) = n)
    (load : (c[pc+2]?.getD 0).toNat = 0x35) (src : (c[pc+3]?.getD 0).toNat = 0x33)
    (len : xs.length ≤ 1022) (p : Reached c i e st cap ⟨pc,xs,m⟩ u) :
    Reached c i e st (cap+8) ⟨pc+4,e.caller :: arg i n :: xs,m⟩ u := by
  have pre : Path c i ⟨pc,xs,m⟩ 6 ⟨pc+3,arg i n::xs,m⟩ := by
    refine Path.first (Proof.Steps.push1 push off) (by simp;omega) ?_
    refine Path.first (g := 3) ?_ (by simp;omega) (.refl _)
    simp only [step,load,arg]
  have post : Storage.Plain c i e ⟨pc+3,arg i n::xs,m⟩ u 2
      ⟨pc+4,e.caller :: arg i n :: xs,m⟩ u := by
    refine Storage.one ?_ ⟨by decide,by simp;omega⟩
    simp only [Storage.step,step,src];rfl
  exact (p.fixed (Storage.Path.ofPure pre)).fixed post

private theorem first (op : (c[pc]?.getD 0).toNat = 0xa3) (rw : e.static = false)
    (p : Reached c i e st cap ⟨pc,[0,32,tag,e.caller,a,tag,b],write 32 n⟩ u) :
    Reached c i e st (cap+1756) ⟨pc+1,[tag,b],write 32 n⟩ (LP.logged u e "Transfer" e.caller a n) := by
  refine p.fixed (cost := 1756) (Storage.one ?_ (by simp))
  simp only [Storage.step,step,op]
  let r := write 32 n
  change Storage.extra 0xa3 e ⟨pc,[0,32,tag,e.caller,a,tag,b],r⟩ u = _
  have same : Storage.extend r 0 32 = r := by simp [Storage.extend,r]
  have free : expand r 0 32 = 0 := by simp [expand,r]
  simp only [Storage.extra,rw,same,free]
  rfl

def logs (u : Storage.State) (e : Storage.Env) (i : Input) (cut net : Nat) :=
  LP.logged (LP.logged u e "Transfer" e.caller (arg i 4) net)
    e "Transfer" e.caller (arg i 36) cut

theorem path (h : check c pc = true) (rw : e.static = false)
    (emit : logTrue c 266 = true) (lim : cap+3650 ≤ 80000)
    (p : Reached c i e st cap ⟨pc,[a,b],[]⟩ u) :
    Finished c i e st 80000 false (write 32 1) (logs u e i a b) := by
  simp only [check,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨s,z,o,⟨d,v⟩,⟨w,n⟩,l,g,r,⟨q,x⟩,y,j,s',z',o',⟨w',n'⟩,l',g',t,h,⟨jump,k⟩,endOp,_⟩,dst⟩ := h
  have push : Path c i ⟨pc+3,[a],write 32 b⟩ 3 ⟨pc+36,[tag,a],write 32 b⟩ := by
    refine Path.first (g := 3) ?_ (by simp) (.refl _)
    simp only [step,d]
    rw [← v]
    rfl
  have m := (store s z o (by simp) p).fixed (Storage.Path.ofPure push)
  have a1 := pair w n l g (by simp) m
  have prep : Path c i ⟨pc+40,[e.caller,arg i 4,tag,a],write 32 b⟩ 8
      ⟨pc+44,[0,32,tag,e.caller,arg i 4,tag,a],write 32 b⟩ := by
    refine Path.first (g := 3) (b := ⟨pc+41,[tag,e.caller,arg i 4,tag,a],write 32 b⟩) ?_ (by simp) ?_
    · simp only [step,r];rfl
    refine Path.first (Proof.Steps.push1 q x) (by simp) ?_
    refine Path.first (g := 2) ?_ (by simp) (.refl _)
    simp only [step,y]
  have a2 := first j rw (a1.fixed (Storage.Path.ofPure prep))
  have a3 := pair w' n' l' g' (by simp) (store s' z' o' (by simp) a2)
  have out : Path c i ⟨pc+52,[e.caller,arg i 36,tag],write 32 a⟩ 17
      ⟨266,[tag,e.caller,arg i 36],write 32 a⟩ := by
    refine Path.first (g := 3) (b := ⟨pc+53,[arg i 36,e.caller,tag],write 32 a⟩) ?_ (by simp) ?_
    · simp only [step,t];rfl
    refine Path.first (g := 3) (b := ⟨pc+54,[tag,e.caller,arg i 36],write 32 a⟩) ?_ (by simp) ?_
    · simp only [step,h];rfl
    refine Path.first (push2 jump k) (by simp) ?_
    refine Path.first (g := 8) ?_ (by simp) (.refl _)
    simp only [step,endOp,ite_eq_left dst]
  apply ReachedFrom.logTrue (tag := tag) (a := e.caller) (b := arg i 36)
    (cap := cap+11+3+8+8+1756+11+8+17) (n := a) (tail := []) _ emit rw (by omega)
  rw [List.append_nil]
  exact a3.fixed (Storage.Path.ofPure out)

end FormalEVM.IR.Ledger.Emit
