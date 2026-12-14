import FormalEVM.LP.Meaning
import FormalEVM.IR.WordReturn

namespace FormalEVM.LP
open EVM IR
open Token (Method arg)
set_option maxRecDepth 12000
set_option maxHeartbeats 650000

variable {live : Scope} {i : Input} {e : Storage.Env} {st t : Storage.State} {s : DSL.State}
  {x cap : Nat}

private theorem reply {m : Bytes} (p : Reached code i e st cap ⟨52,[x],m⟩ t)
    (shape : m = [] ∨ ∃ a b, m = write 32 a ++ write 32 b) (room : cap ≤ 2500) :
    Finished code i e st reserve false (write 32 x) t := by
  have beginReply : Storage.Plain code i e ⟨52,[x],m⟩ t 1 ⟨53,[x],m⟩ t :=
    Storage.one rfl (by simp)
  have q := (p.fixed beginReply).relax (bound := 2501) (Nat.add_le_add_right room 1)
  rcases shape with rfl|⟨a,b,rfl⟩
  · exact q.reply (len := 0) (fee := 6) (tail := []) rfl rfl (by decide) (by simp; rfl) (by decide)
  · exact q.reply (len := 64) (fee := 3) (tail := write 32 b) rfl (by simp) (by decide) rfl (by decide)

def readResult (s : DSL.State) (v : DSL.LP.View) : DSL.Outcome × DSL.State :=
  (⟨.success (v.value s),[]⟩,s)

theorem name (ok : Decodes .name i) (v : DSL.LP.Valid s) (rep : Represents live st s) :
    Realizes live e i .name st s (readResult s .name) := by
  refine .success ((DSL.LP.View.name).fits v) v rep .none ?_
  have q := Paths.readName i e st
  have eq : (if 176 < 256 then ((read 10 (code.drop 73)) <<< 176) % modulus else 0) =
      DSL.LP.nameWord := by decide +kernel
  rw [eq] at q
  exact reply ((beginCall ok e st).fixed q) (.inl rfl) (by decide)

theorem symbol (ok : Decodes .symbol i) (v : DSL.LP.Valid s) (rep : Represents live st s) :
    Realizes live e i .symbol st s (readResult s .symbol) := by
  refine .success ((DSL.LP.View.symbol).fits v) v rep .none ?_
  have q := Paths.readSymbol i e st
  have eq : (if 208 < 256 then ((read 6 (code.drop 103)) <<< 208) % modulus else 0) =
      DSL.LP.symbolWord := by decide +kernel
  rw [eq] at q
  exact reply ((beginCall ok e st).fixed q) (.inl rfl) (by decide)

theorem decimals (ok : Decodes .decimals i) (v : DSL.LP.Valid s) (rep : Represents live st s) :
    Realizes live e i .decimals st s (readResult s .decimals) := by
  refine .success ((DSL.LP.View.decimals).fits v) v rep .none ?_
  exact reply ((beginCall ok e st).fixed (Paths.readDecimals i e st)) (.inl rfl) (by decide)

theorem totalSupply (ok : Decodes .totalSupply i) (v : DSL.LP.Valid s) (rep : Represents live st s) :
    Realizes live e i .totalSupply st s (readResult s .totalSupply) := by
  refine .success v.fits v (rep.same rfl) .none ?_
  have q := ((beginCall ok e st).fixed (Paths.getTotal i e st)).load rfl (by simp)
  have sent := q.fixed (Paths.sendTotal i e (st.touch 1) (st.current 1))
  rw [rep.total] at sent
  exact reply sent (.inl rfl) (by decide)

theorem balanceOf (ok : Decodes .balanceOf i) (v : DSL.LP.Valid s) (rep : Represents live st s) :
    Realizes live e i .balanceOf st s (readResult s (.balanceOf (arg i 4))) := by
  refine .success (v.balance _) v (rep.same rfl) .none ?_
  have clean := ok.first (by simp)
  have get := Paths.getBalance i e st (arg i 4)
  rw [unitKey clean] at get
  let k := units (arg i 4)
  have q := ((beginCall ok e st).fixed get).load rfl (by simp)
  have sent := q.fixed (Paths.sendBalance i e (st.touch k) (st.current k))
  rw [show st.current k = _ from rep.funds _ clean] at sent
  exact reply sent (.inl rfl) (by decide)

theorem allowance (ok : Decodes .allowance i) (v : DSL.LP.Valid s) (rep : Represents live st s)
    (pair : live (arg i 4) (arg i 36)) :
    Realizes live e i .allowance st s (readResult s (.allowance (arg i 4) (arg i 36))) := by
  refine .success (v.limits _ _) v (rep.same rfl) .none ?_
  let a := arg i 4
  let b := arg i 36
  let k := limit a b
  have get : Storage.Plain code i e ⟨217,[a],[]⟩ st 82 ⟨235,[k],write 32 a ++ write 32 b⟩ st :=
    Paths.getLimit i e st a
  have q := ((beginCall ok e st).fixed get).load rfl (by simp)
  have sent := q.fixed (Paths.sendLimit i e (st.touch k) (st.current k) a b)
  rw [show st.current k = _ from rep.limits _ _ pair] at sent
  exact reply sent (.inr ⟨a,b,rfl⟩) (by decide)

end FormalEVM.LP
