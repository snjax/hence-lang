import FormalEVM.Registry.Code
import FormalEVM.Proof.Arithmetic

namespace FormalEVM.Registry
open EVM Proof Proof.Steps
set_option maxRecDepth 36000
set_option maxHeartbeats 2400000

def arg (i : Input) : Nat := read 32 (i.data.drop 4)
def allowed (i : Input) : Prop := i.value = 0 ∧ 36 ≤ i.data.length ∧ arg i < 2^160
instance (i : Input) : Decidable (allowed i) := by unfold allowed; infer_instance

private theorem getId (xs : Bytes) : read 4 (6::0xf2::0xbf::0x62::xs) = 0x06f2bf62 := by
  simp only [EVM.read,List.headD_cons,List.tail_cons]
  decide +kernel

private theorem setupId (xs : Bytes) : read 4 (0x66::0xd3::0x82::3::xs) = 0x66d38203 := by
  simp only [EVM.read,List.headD_cons,List.tail_cons]
  decide +kernel

variable (c : Config) (i : Input)

theorem gate : Path c.runtime i {} 44 ⟨if allowed i then 17 else 163,[arg i],[]⟩ := by
  let hi := arg i >>> 160
  let short := flag (i.data.length < 36)
  let bad := i.value ||| (short ||| hi)
  have eq : bad = 0 ↔ allowed i := by
    simp only [bad,short,hi,allowed,Nat.or_eq_zero_iff,flag_zero,Nat.not_lt,
      Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff]
    omega
  refine Path.first (g:=3) (b:=⟨2,[4],[]⟩) (push1 (by rfl') (by rfl')) (by simp) ?_
  refine Path.first (g:=3) (b:=⟨3,[arg i],[]⟩) (by rfl') (by simp) ?_
  refine Path.first (g:=3) (b:=⟨4,[arg i,arg i],[]⟩) (by rfl') (by simp) ?_
  refine Path.first (g:=3) (b:=⟨6,[160,arg i,arg i],[]⟩) (push1 (by rfl') (by rfl')) (by simp) ?_
  refine Path.first (g:=3) (b:=⟨7,[hi,arg i],[]⟩) (by rfl') (by simp) ?_
  refine Path.first (g:=3) (b:=⟨9,[36,hi,arg i],[]⟩) (push1 (by rfl') (by rfl')) (by simp) ?_
  refine Path.first (g:=2) (b:=⟨10,[i.data.length,36,hi,arg i],[]⟩) (by rfl') (by simp) ?_
  refine Path.first (g:=3) (b:=⟨11,[short,hi,arg i],[]⟩) (by rfl') (by simp) ?_
  refine Path.first (g:=3) (b:=⟨12,[short ||| hi,arg i],[]⟩) (by rfl') (by simp) ?_
  refine Path.first (g:=2) (b:=⟨13,[i.value,short ||| hi,arg i],[]⟩) (by rfl') (by simp) ?_
  refine Path.first (g:=3) (b:=⟨14,[bad,arg i],[]⟩) (by rfl') (by simp) ?_
  refine Path.first (g:=3) (b:=⟨16,[163,bad,arg i],[]⟩) (push1 (by rfl') (by rfl')) (by simp) ?_
  simp only [←eq]
  exact Path.first (g:=10) (conditional (by rfl') (by rw [c.jumps]; decide)) (by simp) (.refl _)

private def term (a pool : Fin (2^160)) (n : Nat) : Nat :=
  pool.val * flag (a.val = n) % modulus

private theorem masked (a p : Fin (2^160)) (n : Nat) :
    term a p n = if n = a.val then p.val else 0 := by
  have lt : p.val < modulus := Nat.lt_trans p.isLt (by decide)
  by_cases h : n = a.val
  · simp [term,flag,h,Nat.mod_eq_of_lt lt]
  · simp [term,flag,h,Ne.symm h]

theorem Config.Valid.tokens {c : Config} (valid : c.Valid) : c.tokenA.val ≠ c.tokenB.val := by
  have different := (List.nodup_cons.mp valid.1).1
  intro eq
  exact different (List.mem_cons.mpr (.inl (Fin.ext eq)))

private theorem merged (valid : c.Valid) (n : Nat) :
    term c.tokenB c.poolB n ||| term c.tokenA c.poolA n = (c.lookup n).val := by
  simp only [masked,Config.lookup]
  by_cases h : n = c.tokenA.val
  · simp [h,valid.tokens]
  by_cases k : n = c.tokenB.val <;> simp [h,k,Ne.symm valid.tokens]

private theorem pushAddr {code : Bytes} {pc offset x : Nat} {i : Input} {s : List Nat}
    (op : (code[pc]?.getD 0).toNat = 0x73)
    (off : pc + 1 = offset) (w : read 20 (code.drop offset) = x) :
    step code i ⟨pc,s,[]⟩ = .next 3 ⟨pc+21,x::s,[]⟩ := by
  apply push20 op
  rw [off,w]

private theorem dup {code : Bytes} {pc x : Nat} {i : Input}
    (op : (code[pc]?.getD 0).toNat = 0x80) :
    step code i ⟨pc,[x],[]⟩ = .next 3 ⟨pc+1,[x,x],[]⟩ := by
  simp only [step,op];rfl

private theorem eqWord {code : Bytes} {pc x y : Nat} {i : Input} {s : List Nat}
    (op : (code[pc]?.getD 0).toNat = 0x14) :
    step code i ⟨pc,x::y::s,[]⟩ = .next 3 ⟨pc+1,flag (x = y)::s,[]⟩ := by
  simp only [step,op]

private theorem mulWord {code : Bytes} {pc x y : Nat} {i : Input} {s : List Nat}
    (op : (code[pc]?.getD 0).toNat = 0x02) :
    step code i ⟨pc,x::y::s,[]⟩ = .next 5 ⟨pc+1,x*y%modulus::s,[]⟩ := by
  simp only [step,op]

private theorem orWord {code : Bytes} {pc x y : Nat} {i : Input}
    (op : (code[pc]?.getD 0).toNat = 0x17) :
    step code i ⟨pc,[x,y],[]⟩ = .next 3 ⟨pc+1,[x|||y],[]⟩ := by
  simp only [step,op]

private theorem swap {code : Bytes} {pc x y : Nat} {i : Input}
    (op : (code[pc]?.getD 0).toNat = 0x90) :
    step code i ⟨pc,[x,y],[]⟩ = .next 3 ⟨pc+1,[y,x],[]⟩ := by
  simp only [step,op];rfl

theorem lookupPath (valid : c.Valid) (n : Nat) : Path c.runtime i ⟨17,[n],[]⟩ 37
    ⟨108,[(c.lookup n).val],[]⟩ := by
  let a := flag (c.tokenA.val = n)
  let b := flag (c.tokenB.val = n)
  let x := term c.tokenA c.poolA n
  let y := term c.tokenB c.poolB n
  refine Path.first (g:=3) (b:=⟨18,[n,n],[]⟩) (dup (by rfl')) (by simp) ?_
  refine Path.first (g:=3) (b:=⟨39,[c.tokenA.val,n,n],[]⟩) (pushAddr (offset:=19) (by rfl') (by rfl) c.readA) (by simp) ?_
  refine Path.first (g:=3) (b:=⟨40,[a,n],[]⟩) (eqWord (by rfl')) (by simp) ?_
  refine Path.first (g:=3) (b:=⟨61,[c.poolA.val,a,n],[]⟩) (pushAddr (offset:=41) (by rfl') (by rfl) c.readX) (by simp) ?_
  refine Path.first (g:=5) (b:=⟨62,[x,n],[]⟩) (mulWord (by rfl')) (by simp) ?_
  refine Path.first (g:=3) (b:=⟨63,[n,x],[]⟩) (swap (by rfl')) (by simp) ?_
  refine Path.first (g:=3) (b:=⟨84,[c.tokenB.val,n,x],[]⟩) (pushAddr (offset:=64) (by rfl') (by rfl) c.readB) (by simp) ?_
  refine Path.first (g:=3) (b:=⟨85,[b,x],[]⟩) (eqWord (by rfl')) (by simp) ?_
  refine Path.first (g:=3) (b:=⟨106,[c.poolB.val,b,x],[]⟩) (pushAddr (offset:=86) (by rfl') (by rfl) c.readY) (by simp) ?_
  refine Path.first (g:=5) (b:=⟨107,[y,x],[]⟩) (mulWord (by rfl')) (by simp) ?_
  rw [← merged c valid n]
  exact Path.first (g:=3) (orWord (by rfl')) (by simp) (.refl _)

private theorem getTag : read 4 (c.runtime.drop (114+1)) = 0x06f2bf62 := by
  have raw : c.runtime.drop (114+1) = 6::0xf2::0xbf::0x62::c.runtime.drop 119 := by rfl'
  rw [raw,getId]

private theorem setupTag : read 4 (c.runtime.drop (123+1)) = 0x66d38203 := by
  have raw : c.runtime.drop (123+1) = 0x66::0xd3::0x82::3::c.runtime.drop 128 := by rfl'
  rw [raw,setupId]

theorem select (pool : Nat) : Path c.runtime i ⟨108,[pool],[]⟩ 33
    ⟨if read 4 i.data = 0x06f2bf62 then 155 else 123,[read 4 i.data,pool],[]⟩ := by
  let tag := read 4 i.data
  let hit := flag (0x06f2bf62 = tag)
  refine Path.first (g:=2) (b:=⟨109,[0,pool],[]⟩) (by rfl') (by simp) ?_
  refine Path.first (g:=3) (b:=⟨110,[read 32 i.data,pool],[]⟩) (by rfl') (by simp) ?_
  refine Path.first (g:=3) (b:=⟨112,[224,read 32 i.data,pool],[]⟩) (push1 (by rfl') (by rfl')) (by simp) ?_
  refine Path.first (g:=3) (b:=⟨113,[read 4 i.data,pool],[]⟩)
    (by rw [← EVM.selector]; rfl') (by simp) ?_
  refine Path.first (g:=3) (b:=⟨114,[tag,tag,pool],[]⟩) (by rfl') (by simp) ?_
  refine Path.first (g:=3) (b:=⟨119,[0x06f2bf62,tag,tag,pool],[]⟩)
    (push4 (by rfl') (getTag c)) (by simp) ?_
  refine Path.first (g:=3) (b:=⟨120,[hit,tag,pool],[]⟩) (by rfl') (by simp) ?_
  refine Path.first (g:=3) (b:=⟨122,[155,hit,tag,pool],[]⟩) (push1 (by rfl') (by rfl')) (by simp) ?_
  have pc : (if hit = 0 then 123 else 155) =
      (if read 4 i.data = 0x06f2bf62 then 155 else 123) := by
    unfold hit tag
    simp only [flag_zero,ite_not,eq_comm (a:=0x06f2bf62)]
  rw [←pc]
  exact Path.first (g:=10) (conditional (by rfl') (by rw [c.jumps]; decide)) (by simp) (.refl _)

theorem requireSetup (tag pool : Nat) : Path c.runtime i ⟨123,[tag,pool],[]⟩ 28
    ⟨if tag = 0x66d38203 ∧ pool ≠ 0 then 135 else 163,[pool],[]⟩ := by
  let bad := 0x66d38203 ^^^ tag
  let emptyAddr := flag (pool = 0)
  refine Path.first (g:=3) (b:=⟨128,[0x66d38203,tag,pool],[]⟩) (push4 (by rfl') (setupTag c)) (by simp) ?_
  refine Path.first (g:=3) (b:=⟨129,[bad,pool],[]⟩) (by rfl') (by simp) ?_
  refine Path.first (g:=3) (b:=⟨130,[pool,bad,pool],[]⟩) (by rfl') (by simp) ?_
  refine Path.first (g:=3) (b:=⟨131,[emptyAddr,bad,pool],[]⟩) (by rfl') (by simp) ?_
  refine Path.first (g:=3) (b:=⟨132,[emptyAddr ||| bad,pool],[]⟩) (by rfl') (by simp) ?_
  refine Path.first (g:=3) (b:=⟨134,[163,emptyAddr ||| bad,pool],[]⟩) (push1 (by rfl') (by rfl')) (by simp) ?_
  have eq : emptyAddr ||| bad = 0 ↔ tag = 0x66d38203 ∧ pool ≠ 0 := by
    simp only [emptyAddr,bad,Nat.or_eq_zero_iff,flag_zero,xor_zero]
    exact ⟨fun h => ⟨h.2.symm,h.1⟩,fun h => ⟨h.2,h.1.symm⟩⟩
  simp only [←eq]
  exact Path.first (g:=10) (conditional (by rfl') (by rw [c.jumps]; decide)) (by simp) (.refl _)

end FormalEVM.Registry
