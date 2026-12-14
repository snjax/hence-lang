import FormalEVM.Stable.Paths

namespace FormalEVM.Stable
open EVM
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

theorem checked : router.Checked code where
  selected m := by
    change router.lookup (methodID (method m).toSignature.canonical) = _
    rw [← (binding m).1]
    exact (binding m).2.2.2
  table i := by
    have h := tablePath i
    have eq : entry (slot (sig i)) = router.target (sig i) := locations ⟨_,index _⟩
    rw [eq] at h
    exact h
  guard m i := by
    obtain ⟨id,size,last,_⟩ := binding m
    have ok : failed m i = 0 ↔ router.Matches m i := Proof.Router.check id size last
    have h : Path code i ⟨(header m).body - 1,[reject,failed m i],[]⟩ 10
        ⟨if failed m i = 0 then (header m).body else reject,[],[]⟩ :=
      .cons (branch m i _) (by simp) (.refl _)
    have eq : (if failed m i = 0 then (header m).body else reject) =
        (if router.Matches m i then (header m).body else reject) :=
      ite_congr (propext ok) (fun _ => rfl) (fun _ => rfl)
    rw [eq] at h
    have fee : 10 ≤ router.guardCost m := by cases m <;> decide
    have full := (guards m i).trans h
    rw [Nat.sub_add_cancel fee] at full
    exact full

def arg (i : Input) (off : Nat) := read 32 (i.data.drop off)

def arguments (i : Input) : Method → List Nat
  | .totalShares => []
  | .reserves | .adminFees | .seed => [arg i 4]
  | _ => [arg i 4,arg i 36]

def Decodes (m : Method) (i : Input) : Prop :=
  i.value = 0 ∧ router.Matches m i ∧ (method m).toSignature.accepts (arguments i m) = true

def hasAddress (m : Method) := m = .reserves ∨ m = .adminFees

instance (m : Method) : Decidable (hasAddress m) := by unfold hasAddress; infer_instance

def clean (m : Method) (i : Input) := hasAddress m → arg i 4 >>> 160 = 0

private def types : Method → List DSL.Ty
  | .totalShares => []
  | .reserves | .adminFees => [.address]
  | .seed => [.uint]
  | _ => [.uint,.uint]

private theorem inputs (m : Method) (i : Input) (s : DSL.Signature) (h : s.inputs = types m) :
    s.accepts (arguments i m) = true ↔ clean m i := by
  have a : arg i 4 < 2^256 := read_lt 32 _
  have b : arg i 36 < 2^256 := read_lt 32 _
  unfold DSL.Signature.accepts
  rw [h]
  cases m <;> simp [types,DSL.Ty.fits,arguments,clean,hasAddress,a,b,Nat.shiftRight_eq_div_pow,
    Nat.div_eq_zero_iff_lt (by decide : 0 < 2^160)]

theorem clean_iff (m : Method) (i : Input) :
    (method m).toSignature.accepts (arguments i m) = true ↔ clean m i :=
  inputs m i _ (by cases m <;> rfl)

theorem unambiguous {i : Input} {m n : Method} (h : Decodes m i) (g : Decodes n i) :
    m = n := checked.unique h.2.1 g.2.1

private theorem lastReserve (i : Input) (c x : Nat) :
    step code i ⟨114,[reject,c,x],[]⟩ =
      .next 10 ⟨if c = 0 then 115 else reject,[x],[]⟩ := by
  have h : reject ∈ jumpdests code := by rw [destinations]; decide
  have op : (code[114]?.getD 0).toNat = 87 := by decide
  simp only [step,op,ite_eq_left h]
  split <;> rfl

private theorem addressReserve (i : Input) :
    Path code i ⟨105,[],[]⟩ 28
      ⟨if arg i 4 >>> 160 = 0 then 115 else reject,[arg i 4],[]⟩ := by
  refine Path.first (g := 3) (b := ⟨107,[4],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨108,[arg i 4],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨109,[arg i 4,arg i 4],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨111,[160,arg i 4,arg i 4],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨112,[arg i 4 >>> 160,arg i 4],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨114,[reject,arg i 4 >>> 160,arg i 4],[]⟩) (by rfl) (by simp) ?_
  exact .cons (lastReserve i _ _) (by simp) (.refl _)

private theorem lastFees (i : Input) (c x : Nat) :
    step code i ⟨82,[reject,c,x],[]⟩ =
      .next 10 ⟨if c = 0 then 83 else reject,[x],[]⟩ := by
  have h : reject ∈ jumpdests code := by rw [destinations]; decide
  have op : (code[82]?.getD 0).toNat = 87 := by decide
  simp only [step,op,ite_eq_left h]
  split <;> rfl

private theorem addressFees (i : Input) :
    Path code i ⟨73,[],[]⟩ 28
      ⟨if arg i 4 >>> 160 = 0 then 83 else reject,[arg i 4],[]⟩ := by
  refine Path.first (g := 3) (b := ⟨75,[4],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨76,[arg i 4],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨77,[arg i 4,arg i 4],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨79,[160,arg i 4,arg i 4],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨80,[arg i 4 >>> 160,arg i 4],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨82,[reject,arg i 4 >>> 160,arg i 4],[]⟩) (by rfl) (by simp) ?_
  exact .cons (lastFees i _ _) (by simp) (.refl _)

theorem address (i : Input) (m : Method) (h : hasAddress m) :
    Path code i ⟨router.bodyPC m,[],[]⟩ 28
      ⟨if arg i 4 >>> 160 = 0 then (header m).body + 10 else reject,[arg i 4],[]⟩ := by
  rcases h with rfl | rfl
  · exact addressReserve i
  · exact addressFees i

def body (i : Input) (m : Method) : Frame :=
  if hasAddress m then ⟨(header m).body + 10,[arg i 4],[]⟩ else ⟨router.bodyPC m,[],[]⟩

def fee (m : Method) := router.fee m + if hasAddress m then 28 else 0

theorem decoded {m : Method} {i : Input} (ok : Decodes m i) :
    Path code i router.start (fee m) (body i m) := by
  have h := checked.matched ok.2.1
  by_cases view : hasAddress m
  · have tail := address i m view
    rw [ite_eq_left ((clean_iff _ _).mp ok.2.2 view)] at tail
    rw [body,fee,ite_eq_left view,ite_eq_left view]
    exact h.trans tail
  · simp only [fee,body,ite_eq_right view,Nat.add_zero]
    exact h

theorem malformed (i : Input) (zero : i.value = 0) (bad : ∀ m, ¬ Decodes m i) :
    ∃ gas s, Path code i router.start gas ⟨reject,s,[]⟩ ∧ s.length ≤ 1 := by
  by_cases h : ∃ m, router.Matches m i
  · obtain ⟨m,match_⟩ := h
    have notClean : ¬ clean m i :=
      fun ok => bad m ⟨zero,match_,(clean_iff _ _).mpr ok⟩
    have view : hasAddress m := Classical.byContradiction
      (fun ne => notClean (fun e => (ne e).elim))
    have dirty : arg i 4 >>> 160 ≠ 0 := fun z => notClean (fun _ => z)
    have tail := address i m view
    rw [ite_eq_right dirty] at tail
    exact ⟨_,_,(checked.matched match_).trans tail,by simp⟩
  · exact checked.missed (not_exists.mp h)

end FormalEVM.Stable
