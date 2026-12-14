import FormalEVM.Proof.Cell.History
import FormalEVM.DSL.Cell.Reachable

namespace FormalEVM.Proof.Cell
open EVM DSL.Cell.Mean
open World.Surface (Single)
set_option maxRecDepth 10000

/-- A canonical nonpayable setter call in a fresh transaction with no
    access list. As for Invocation.run, gas is the frame's execution budget. -/
def encoded (u : String) (account sender gas y : Nat) : Invocation :=
  { input := ⟨EVM.write 4 (methodID (u ++ "(uint256)")) ++ EVM.write 32 y,0⟩
    env := { caller := sender,self := account }
    gas
    fresh := some [] }

variable {c : DSL.Contract} {slot v u : String} {guarded : Bool} {d bound : Nat}
  {s final : Storage.State} {x account sender gas y : Nat} {ys prior : List Nat} {rs : List Result}
  {init rt : Bytes} {prices : Prices} {intrinsic paid fee : Nat}

private theorem selector (u : String) (account sender gas y : Nat) :
    read 4 (encoded u account sender gas y).input.data = methodID (u ++ "(uint256)") :=
  (read_write 4 _).trans (Nat.mod_eq_of_lt (methodID_lt _))

private theorem argument (u : String) (account sender gas : Nat) (word : y < modulus) :
    read 32 ((encoded u account sender gas y).input.data.drop 4) = y :=
  (read_write 32 _).trans (Nat.mod_eq_of_lt word)

private theorem selected (shape : DSL.Cell.Shape c slot v u (formula d) guarded)
    (diff : methodID (v ++ "()") ≠ methodID (u ++ "(uint256)"))
    (account sender gas y : Nat) :
    Single c (encoded u account sender gas y).input :=
  single shape diff _ ⟨rfl,.inr ⟨by simp [encoded],selector _ _ _ _ _⟩⟩

def Completed (rs : List Result) :=
  ∀ r ∈ rs, ∃ data left, r = .done false data left

private theorem funded {r : Result} {i : Invocation} (explained : Explained c bound u i x r)
    (valid : Single c i.input) (ok : i.env.static = false) (budget : bound ≤ i.gas) :
    ∃ data left, r = .done false data left := by
  have mutable : ¬ denied u i := fun h => Bool.noConfusion (ok.symm.trans h.1)
  cases r with
  | unsupported => exact False.elim explained
  | exception =>
    rcases explained with low|bad|bad
    · exact False.elim (Nat.not_lt_of_ge budget low)
    · exact False.elim (mutable bad)
    · exact False.elim (bad valid)
  | done reverted data left =>
    cases reverted with
    | false => exact ⟨data,left,rfl⟩
    | true =>
      rcases explained with ⟨_,bad|bad⟩
      · exact False.elim (mutable bad)
      · exact False.elim (bad valid)

private theorem delivered (shape : DSL.Cell.Shape c slot v u (formula d) guarded)
    (diff : methodID (v ++ "()") ≠ methodID (u ++ "(uint256)"))
    (budget : bound ≤ gas) (words : ∀ y ∈ ys, y < modulus)
    (audit : Audit c bound d x u prior (ys.map (encoded u account sender gas)) rs) :
    Completed rs ∧ inputs u (ys.map (encoded u account sender gas)) rs = ys := by
  induction ys generalizing prior rs with
  | nil =>
    cases rs with
    | nil => exact ⟨by simp [Completed],rfl⟩
    | cons => exact False.elim audit
  | cons y tail ih =>
    cases rs with
    | nil => exact False.elim audit
    | cons r rest =>
      obtain ⟨head,after⟩ := audit
      obtain ⟨data,left,rfl⟩ := funded head (selected shape diff _ _ _ _) rfl budget
      obtain ⟨complete,eq⟩ := ih (fun a ha => words a (List.mem_cons_of_mem _ ha)) after
      constructor
      · intro r member
        rcases List.mem_cons.mp member with rfl|later
        · exact ⟨_,_,rfl⟩
        · exact complete r later
      · simp only [List.map_cons,inputs,values,selector,ite_true,argument _ _ _ _ (words y (by simp)),eq]
        rfl

/-- All word-sized update streams can be replayed without dropping a single
    input. No success premise occurs, including for inputs near 2^256. -/
theorem Package.progress (cert : Package prices c init rt intrinsic paid fee)
    (shape : DSL.Cell.Shape c slot v u (formula d) guarded) (divisor : 2 ≤ d)
    (valid : sender < 2^160) (budget : 22113 + prices.updateCost + fee ≤ gas)
    (word : s.current 0 < modulus) (words : ∀ y ∈ ys, y < modulus)
    (run : series rt s (ys.map (encoded u account sender gas)) = (rs,final)) :
    Rounded c (22113 + prices.updateCost + fee) d u s (ys.map (encoded u account sender gas)) rs final ∧
      Completed rs ∧ inputs u (ys.map (encoded u account sender gas)) rs = ys := by
  have addr : ∀ i ∈ ys.map (encoded u account sender gas), i.env.caller < 2^160 := by
    intro i member
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    exact valid
  have rounded := cert.history shape divisor addr word run
  obtain ⟨s',v',u',expr,g',other,diff,_⟩ := cert.model
  have names : [v',u'] = [v,u] :=
    congrArg (List.map (fun m : DSL.Method => m.name)) (other.methods.symm.trans shape.methods)
  simp only [List.cons.injEq,and_true] at names
  obtain ⟨rfl,rfl⟩ := names
  exact ⟨rounded,delivered shape diff budget words rounded.every⟩

/-- Replay the committed stream of any abstract history, omitting getter
    calls and rejected attempts. The canonical encoding reaches the same
    represented value and preserves every unrelated slot. -/
theorem Package.replay {start t : DSL.State} (cert : Package prices c init rt intrinsic paid fee)
    (shape : DSL.Cell.Shape c slot v u (formula d) guarded) (divisor : 2 ≤ d)
    (valid : sender < 2^160) (budget : 22113 + prices.updateCost + fee ≤ gas)
    (rep : Represents slot s start) (h : History c u start ys t)
    (run : series rt s (ys.map (encoded u account sender gas)) = (rs,final)) :
    Completed rs ∧ inputs u (ys.map (encoded u account sender gas)) rs = ys ∧
      Represents slot final t ∧ ∀ k, k ≠ 0 → final.current k = s.current k := by
  obtain ⟨proof,done,eq⟩ := cert.progress shape divisor valid budget rep.2 (h.arguments shape) run
  refine ⟨done,eq,⟨?_,proof.word⟩,proof.framed⟩
  have value := proof.exact
  dsimp only at value
  rw [eq,rep.1] at value
  exact value.trans (h.tight shape (by omega)).exact.symm

/-- The complete error spectrum is attained by real initcode followed by
    ABI bytes. After k funded transactions the possible errors are exactly
    r / d^k for 0 ≤ r < d^k, even when the access lists are empty. -/
theorem Package.spectrum {budget : Nat} (cert : Package prices c init rt intrinsic paid fee)
    (shape : DSL.Cell.Shape c slot v u (formula d) guarded) (divisor : 2 ≤ d)
    (wire : d ≤ modulus) (valid : sender < 2^160)
    (deploy : max intrinsic paid ≤ budget) (funds : 22113 + prices.updateCost + fee ≤ gas)
    (account k r : Nat) :
    (∃ (ys : List Nat) (rs : List Result) (final : Storage.State),
      ys.length = k ∧ (∀ y ∈ ys, y < modulus) ∧
      EVM.Deployment.run init sender account 0 budget [] =
        .created rt (EVM.Deployment.initial account []) paid ∧
      series rt (EVM.Deployment.initial account []) (ys.map (encoded u account sender gas)) =
        (rs,final) ∧ Completed rs ∧ inputs u (ys.map (encoded u account sender gas)) rs = ys ∧
      (reference d 0 ys).num = final.current 0 * d^k + r) ↔ r < d^k := by
  constructor
  · rintro ⟨ys,rs,final,rfl,words,_,run,_,eq,value⟩
    have proof := (cert.progress shape divisor valid funds
      (by change 0 < modulus; decide) words run).1
    obtain ⟨z,same,small⟩ := proof.error
    rw [eq] at same small
    change (reference d 0 ys).num = _ at same
    rw [value] at same
    exact Nat.add_left_cancel same ▸ small
  · intro limit
    obtain ⟨ys,len,h,value⟩ := attainable shape divisor wire limit
    have creation : EVM.Deployment.run init sender account 0 budget [] =
        .created rt (EVM.Deployment.initial account []) paid := by
      obtain ⟨base,total⟩ := Nat.max_le.mp deploy
      simp [cert.deployment.receipt,EVM.Deployment.install,EVM.Deployment.accessFee,
        Nat.not_lt_of_ge base,Nat.not_lt_of_ge total]
    rcases run : series rt (EVM.Deployment.initial account [])
        (ys.map (encoded u account sender gas)) with ⟨rs,final⟩
    have initial : Represents slot (EVM.Deployment.initial account []) DSL.empty :=
      ⟨rfl,by change 0 < modulus; decide⟩
    obtain ⟨done,eq,post,_⟩ := cert.replay shape divisor valid funds initial h run
    refine ⟨ys,rs,final,len,h.arguments shape,creation,run,done,eq,?_⟩
    simp [post.1,DSL.empty,value]

end FormalEVM.Proof.Cell
