import FormalEVM.IR.Auto.Batch.Timed
import FormalEVM.IR.Auto.FrameLink

namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution.Creation
variable {σ : Type} {p : Plan} {r : Request} {args : List Nat}
  {c rt data : Bytes} {ctor : DSL.Fixed.Constructor σ}
  {encode : σ → List Nat} {inv : σ → Prop}

/-- The complete storage function, including the default at every unused key. -/
def Exact (ws : List Nat) (s : Storage.State) :=
  s.current = FrameProof.overlay ws (fun _ => 0)

theorem Exact.fits {a : σ} {s : Storage.State} (h : Exact (encode a) s) :
    FrameProof.Fits encode a s := by
  funext k
  unfold Exact at h
  rw [h]
  simp only [FrameProof.overlay]
  cases (encode a)[k]? <;> rfl

/-- Check a finite list of equalities by symbolic reduction. Prove once
    that keys beyond that list are untouched even for arbitrary arguments. -/
theorem prefixExact {ws : List Nat} {n : Nat}
    (bound : p.keys.all (· < n) = true)
    (slots : (List.range n).map (prefixState p r args).current = ws) :
    Exact ws (prefixState p r args) := by
  subst ws
  funext k
  unfold FrameProof.overlay
  by_cases inside : k < n
  · rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using inside),
        List.getElem_range]; rfl
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt inside)]
    cases ht : p.timed
    · simp only [Plan.keys,ht,Bool.false_eq_true,↓reduceIte,List.all_eq_true,decide_eq_true_eq] at bound
      have fresh : k ∉ p.writes.map Binding.key := fun h => inside (bound k h)
      simp only [prefixState,stamp,ht,Bool.false_eq_true,↓reduceIte,untouched fresh]
      rfl
    simp only [Plan.keys,ht,↓reduceIte,List.all_eq_true,List.forall_mem_cons,decide_eq_true_eq] at bound
    have fresh : k ∉ p.writes.map Binding.key := fun h => inside (bound.2 k h)
    simp only [prefixState,stamp,ht,↓reduceIte]
    rw [untouched fresh,Storage.State.store_other _ _ (by omega)]
    rfl

/-- The scalar rule may only certify a plan without an address credit. -/
theorem exactOf {ws : List Nat} {n : Nat}
    (bound : (p.credit.isNone && p.keys.all (· < n)) = true)
    (slots : (List.range n).map (state p r args).current = ws) :
    Exact ws (state p r args) := by
  obtain ⟨absent,keys⟩ := Bool.and_eq_true_iff.mp bound
  have empty : p.credit = none := by simpa using absent
  simp only [state,empty,InitialCredit.apply] at slots ⊢
  exact prefixExact keys slots

def admits (p : Plan) (r : Request) (args : List Nat) :=
  clean p.types args && Nonzero.clean p.nonzero args &&
    Distinct.clean p.distinct args && decide (r.now.val + p.delay < modulus)

def invoke (ctor : DSL.Fixed.Constructor σ) (r : Request) (args : List Nat) :=
  ctor.init ⟨r.sender.val,r.addr.val,r.now.val⟩ args

def Meaning (p : Plan) (ctor : DSL.Fixed.Constructor σ) (encode : σ → List Nat)
    (inv : σ → Prop) :=
  ∀ r args, args.length = p.types.length →
    if admits p r args then
      ∃ a, invoke ctor r args = .done a ∧ Exact (encode a) (state p r args) ∧
        (state p r args).Valid ∧ inv a
    else invoke ctor r args = .fail

def atom : DSL.Ty → Option DSL.Fixed.Atom
  | .address => some .address
  | .uint => some .uint
  | _ => none

structure Verified (c rt : Bytes) (p : Plan) (ctor : DSL.Fixed.Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) : Prop where
  bytes : checked c rt p = true
  size : c.length + 32*p.types.length ≤ 49152
  abi : p.types.map atom = (ctor.inputs.flatMap DSL.Fixed.Field.layout).map some
  link : Meaning p ctor encode inv

theorem decode_length (n : Nat) (data : Bytes) : (decode n data).length = n := by
  induction n generalizing data with
  | zero => rfl
  | succ n ih => rw [decode_cons,List.length_cons,ih]

theorem Verified.deployed (v : Verified c rt p ctor encode inv)
    {code : Bytes} {s : Storage.State} {fee : Nat}
    (h : World.Execution.Creation.run (c ++ data) r = .created code s fee) :
    r.value = 0 ∧ p.acceptsLength data.length ∧ code = rt ∧
    ∃ a, invoke ctor r (decode p.types.length data) = .done a ∧
      Exact (encode a) s ∧ s.Valid ∧ inv a := by
  rw [run v.bytes] at h
  simp only [receipt,Deployment.install,Deployment.reject] at h
  split at h
  · cases h
  split at h
  · next ok =>
    split at h
    · next canonical =>
      split at h
      · next nz =>
        split at h
        · next unique =>
          split at h
          · next fits =>
            split at h
            · cases h
            split at h
            · cases h
            cases h
            have proof := v.link r _ (decode_length p.types.length data)
            simp only [admits,canonical,nz,unique,decide_eq_true fits,Bool.and_self,↓reduceIte] at proof
            exact ⟨ok.1,ok.2,rfl,proof⟩
          · split at h <;> first | cases h | split at h <;> cases h
        · split at h <;> first | cases h | split at h <;> cases h
      · split at h <;> first | cases h | split at h <;> cases h
    · split at h <;> first | cases h | split at h <;> cases h
  · split at h <;> first | cases h | split at h <;> cases h

theorem Exact.valid {ws : List Nat} {s : Storage.State} (h : Exact ws s)
    (lim : ∀ x ∈ ws, x < modulus) : s.Valid := by
  intro k _
  rw [show s.current = _ from h,FrameProof.overlay]
  by_cases hk : k < ws.length
  · rw [List.getElem?_eq_getElem hk]
    exact lim _ (List.getElem_mem hk)
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hk)]
    change 0 < 2^256; decide

/-- The fee for a permitted suffix includes its intrinsic byte and word charges.
    Runtime deposit, argument decoding and storage charges are unchanged. -/
def requiredWithSuffix (c rt : Bytes) (p : Plan) (args : List Nat) (r : Request)
    (suffix : Bytes) :=
  let abi := 29 + loadFee (rt.length + 32*p.types.length) + checks p.types args
  intrinsic (c ++ (Batch.encode args ++ suffix)) r +
    (abi + Nonzero.checks p.nonzero args + Distinct.checks p.distinct args +
      p.clockFee + writeFee p r args) + Deployment.deposit rt

def required (c rt : Bytes) (p : Plan) (args : List Nat) (r : Request) :=
  requiredWithSuffix c rt p args r []

theorem Verified.progressWithSuffix (v : Verified c rt p ctor encode inv)
    {a : σ} (len : args.length = p.types.length) (ok : invoke ctor r args = .done a)
    (suffix : Bytes) (permitted : p.allowSuffix = true ∨ suffix = [])
    (small : c.length + (32*p.types.length + suffix.length) ≤ 49152)
    (empty : r.value = 0) (enough : requiredWithSuffix c rt p args r suffix ≤ r.gas) :
    World.Execution.Creation.run (c ++ (Batch.encode args ++ suffix)) r =
      .created rt (state p r args) (requiredWithSuffix c rt p args r suffix) := by
  have admitted : admits p r args = true := by
    have h := v.link r args len
    split at h
    · assumption
    · rw [ok] at h
      contradiction
  simp only [admits,Bool.and_eq_true,decide_eq_true_eq] at admitted
  obtain ⟨⟨⟨abi,nz⟩,unique⟩,fits⟩ := admitted
  have size : p.acceptsLength (32*p.types.length + suffix.length) := by
    rcases permitted with allow | rfl
    · simp [Plan.acceptsLength,acceptsSize,allow]
    · exact p.acceptsCanonical
  have encoded : (Batch.encode args).length = 32*p.types.length := by rw [encode_length,len]
  have base : intrinsic (c ++ (Batch.encode args ++ suffix)) r ≤ r.gas := by
    simp only [requiredWithSuffix] at enough; omega
  rw [run v.bytes]
  simp only [receipt,decodePrefix suffix encoded,roundtrip abi,List.length_append,encoded,size,
    Nat.not_lt_of_ge small,empty,abi,nz,unique,fits,and_self,↓reduceIte]
  exact show Deployment.install r.gas (intrinsic (c ++ (Batch.encode args ++ suffix)) r)
      (requiredWithSuffix c rt p args r suffix) rt (state p r args) = _ from by
    rw [Deployment.install,ite_eq_right (Nat.not_lt_of_ge base),ite_eq_right (Nat.not_lt_of_ge enough)]

theorem Verified.progress (v : Verified c rt p ctor encode inv)
    {a : σ} (len : args.length = p.types.length) (ok : invoke ctor r args = .done a)
    (empty : r.value = 0) (enough : required c rt p args r ≤ r.gas) :
    World.Execution.Creation.run (c ++ Batch.encode args) r =
      .created rt (state p r args) (required c rt p args r) := by
  simpa only [required,List.append_nil] using v.progressWithSuffix len ok [] (.inr rfl) v.size empty enough

/-- A failing source condition forbids installation even with arbitrary gas. -/
theorem Verified.denied (v : Verified c rt p ctor encode inv)
    (bad : invoke ctor r (decode p.types.length data) = .fail)
    (code : Bytes) (s : Storage.State) (fee : Nat) :
    World.Execution.Creation.run (c ++ data) r ≠ .created code s fee := by
  intro ok
  obtain ⟨_,_,_,a,hit,_⟩ := v.deployed ok
  rw [bad] at hit
  contradiction

end FormalEVM.IR.Auto.Batch.Timed
