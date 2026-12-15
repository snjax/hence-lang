import FormalEVM.IR.Auto.ServicePriceInputs

/-! Price continuations after a reserve read. For exact output the extra
    word is an arbitrary peer reply, including zero. The explicit reserve
    branch must reject before entering the arithmetic in that case if
    the token reserve is also zero. -/
namespace FormalEVM.IR.Auto.ServiceRoutedPrice
open EVM World.Execution DSL.Exchange ServicePriceInputs
open World hiding Bytes
set_option maxRecDepth 12000
set_option maxHeartbeats 400000

def check (code : Bytes) (reject ri ro riPrice roPrice inputEntry outputEntry : Nat)
    (routes : List QuoteReplay.Route) : Bool :=
  ServicePriceInputs.prelude code ri reject .tokenToEth .input ⟨inputEntry,riPrice⟩ &&
  Region.sees code ro [.op 0x5b,.lit 2 roPrice,.op 0x81,.op 0x47,.op 0x5f,.op 0x51,
    .op 0x80,.op 0x15,.lit 1 reject,.op 0x57,.lit 2 outputEntry,.op 0x56] &&
  decide (roPrice = ro + 17 ∧ roPrice ∈ jumpdests code ∧ ri ∈ jumpdests code ∧ ro ∈ jumpdests code) &&
  routes.any (fun r => r.exact == .input && r.priceAt == inputEntry) &&
  routes.any (fun r => r.exact == .output && r.priceAt == outputEntry)

/-- The result of the DSL expression determines the continuation and cost.
    The word returned by the peer stays in the tail on the exact-output path. -/
def priced (code : Bytes) (d : Snapshot) (source : EVM.Frame) (gas reject exit resume : Nat)
    (xs : List Nat) (m : Bytes) (e : Exact) (r n : Nat) : Prop :=
  let result := price e r d.balance n
  ReadPath code d source (withPrice gas reject exit e result)
    (landing reject resume m xs (Exchange.Price.evaluate e r d.balance n) result)

structure Certificate (code : Bytes) (reject exit ri ro riPrice roPrice : Nat) : Prop where
  gate : Gate.Installed code reject
  valid : ri ∈ jumpdests code ∧ ro ∈ jumpdests code
  input : ∀ (d : Snapshot) (xs : List Nat) (m : Bytes) (r : Nat),
    xs.length ≤ 1017 → 32 ≤ m.length → read 32 m = r → d.balance < modulus →
    0 < read 32 (d.input.data.drop 4) →
    priced code d ⟨ri,xs,m⟩ 31 reject exit riPrice xs m .input r (read 32 (d.input.data.drop 4))
  output : ∀ (d : Snapshot) (xs : List Nat) (m : Bytes) (r n : Nat),
    xs.length ≤ 1016 → 32 ≤ m.length → read 32 m = r → d.balance < modulus → n < modulus →
    let source : EVM.Frame := ⟨ro,n::xs,m⟩
    if r = 0 then price .output r d.balance n = .failure .empty ∧
      ReadPath code d source 36 ⟨reject,r::d.balance::n::roPrice::n::xs,m⟩
    else priced code d source 47 reject exit roPrice (n::xs) m .output r n

variable {code : Bytes} {exit ri ro riPrice roPrice inputEntry outputEntry : Nat}

theorem certify {raw deps plan ts receiver hs rs routes query reply}
    (prices : ServiceQuotes.Certificate raw deps code plan ts receiver hs rs routes query reply exit)
    (ok : check code (GatedBucket.rejectPC plan) ri ro riPrice roPrice inputEntry outputEntry
      routes = true) :
    Certificate code (GatedBucket.rejectPC plan) exit ri ro riPrice roPrice := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨direct,body⟩,_,valid,sites⟩,input⟩,output⟩ := ok
  have gate := GatedBucket.installed prices.decoded.admission.router.checked
  have leave := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp prices.query).1).2
  have kernelAt (e : Exact) (pc : Nat)
      (shared : routes.any (fun r => r.exact == e && r.priceAt == pc) = true) :
      Exchange.Price.check code pc (GatedBucket.rejectPC plan) exit e = true := by
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at shared
    obtain ⟨route,member,kind,target⟩ := shared
    have kernel := (Bool.and_eq_true_iff.mp (prices.paths route member).resume).2
    rwa [kind,target] at kernel
  refine ⟨gate,sites,?_,?_⟩
  · intro d xs m r room fits word bound pos
    have h : Checked code ri (GatedBucket.rejectPC plan) exit .tokenToEth .input
        ⟨inputEntry,riPrice⟩ := ⟨Bool.and_eq_true_iff.mpr ⟨direct,kernelAt _ _ input⟩,leave⟩
    exact execute (h.tokenPath (d := d) room fits word) h.kernel leave h.resume.2 room
      (word ▸ EVM.read_lt 32 m) bound (EVM.read_lt 32 _) (.inl pos)
  · intro d xs m r n room fits word bound amountBound
    have kernel := kernelAt _ _ output
    have entry := kernel
    simp only [Exchange.Price.check,Bool.and_eq_true,decide_eq_true_eq] at entry
    obtain ⟨⟨⟨⟨⟨dest,_⟩,_⟩,_⟩,_⟩,_⟩ := entry
    simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq] at body
    obtain ⟨start,⟨ret,p⟩,copy,self,z,load,dup,test,⟨bad,addr⟩,br,⟨go,v⟩,jump,_⟩ := body
    have prepare : ReadPath code d ⟨ro,n::xs,m⟩ 36
        ⟨if r = 0 then GatedBucket.rejectPC plan else ro+13,r::d.balance::n::roPrice::n::xs,m⟩ := by
      walk_inputs ReadPath.dest start (by simp; omega), ReadPath.push2 _ ret p (by simp; omega),
        ReadPath.dup2 copy (by simp; omega), ReadPath.selfbalance self (by simp; omega),
        ReadPath.zero z (by simp; omega), ReadPath.load (off := 0) load fits word (by simp; omega),
        ReadPath.dup1 dup (by simp; omega), ReadPath.iszero test (by simp; omega),
        ReadPath.push1 _ bad addr (by simp; omega), ReadPath.branch br gate.gate.valid (by simp; omega)
      simp only [Proof.flag_zero,ite_not]
      exact .refl _
    by_cases empty : r = 0
    · simp only [ite_eq_left empty] at prepare ⊢
      exact ⟨by simp [price,empty],prepare⟩
    · simp only [ite_eq_right empty] at prepare ⊢
      have call : ReadPath code d ⟨ro+13,r::d.balance::n::roPrice::n::xs,m⟩ 11
          ⟨outputEntry,r::d.balance::n::roPrice::n::xs,m⟩ := by
        walk_inputs ReadPath.push2 _ go v (by simp; omega)
        exact ReadPath.jump jump dest (by simp; omega)
      exact execute (prepare.trans call) kernel leave valid (by simp; omega)
        (word ▸ EVM.read_lt 32 m) bound amountBound (.inr ⟨rfl,Nat.pos_of_ne_zero empty⟩)

end FormalEVM.IR.Auto.ServiceRoutedPrice
