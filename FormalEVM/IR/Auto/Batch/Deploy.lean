import FormalEVM.IR.Auto.Batch.Guard
import FormalEVM.IR.Auto.Batch.Fields
import FormalEVM.IR.Auto.Parameter.Finish

namespace FormalEVM.IR.Auto.Batch
open EVM Region

def final (n : Nat) : List Insn := [.lit 2 n,.op 0x5f,.op 0xf3]

def checked (c rt : Bytes) (ts : List DSL.Ty) (bs : Schedule) : Bool :=
  let stop := Schedule.after bs.fixed bs.fields (Pairwise.after bs.distinct (after ts 24))
  let off := stop + 5
  Deployment.validCode rt && decide (2301 ≤ Deployment.deposit rt) &&
    decide (c.length = off + rt.length) && decide (c.drop off = rt) &&
    decide (15 ≤ c.length) && decide (15 ∈ jumpdests c) && reject c denial &&
    site c 0 (head (c.length + 32*ts.length)) &&
    site c 15 (loader (rt.length + 32*ts.length) off) &&
    guards c ts 24 rt.length &&
    Pairwise.guards c rt.length ts.length bs.distinct (after ts 24) &&
    Schedule.stores c rt.length ts.length bs.fixed bs.fields (Pairwise.after bs.distinct (after ts 24)) &&
    site c stop (final rt.length)

def cost (rt : Bytes) (ts : List DSL.Ty) (bs : Schedule) (args : List Nat)
    (sender : Nat) (s : Storage.State) :=
  (29 + loadFee (rt.length + 32*ts.length) + checks ts args) + Pairwise.checks sender args bs.distinct +
    Schedule.pay sender args bs.fixed bs.fields s + 5

def receipt (c rt : Bytes) (ts : List DSL.Ty) (bs : Schedule) (data : Bytes)
    (sender addr value gas : Nat) (access : Deployment.AccessList) : Deployment.Receipt :=
  let base := Deployment.base (c ++ data) + Deployment.accessFee access
  let args := decode ts.length data
  let s := Deployment.initial addr access
  if 49152 < (c ++ data).length then .invalid
  else if value = 0 ∧ data.length = 32*ts.length then
    if clean ts args then
      if Pairwise.clean bs.distinct sender args then
        Deployment.install gas base (base + cost rt ts bs args sender s + Deployment.deposit rt)
          rt (apply sender args (bs.atSender sender args) s)
      else Deployment.reject gas base
        (base + (29 + loadFee (rt.length + 32*ts.length) + checks ts args + Pairwise.checks sender args bs.distinct + 5)) []
    else Deployment.reject gas base
      (base + (29 + loadFee (rt.length + 32*ts.length) + checks ts args + 5)) []
  else Deployment.reject gas base (base + (29+5)) []

/-- Owners must be real addresses. Exact deployment fees also require that
    no update earns a refund. Distinct writes prove this via Batch.refund.
    Repeated credits can instead establish it directly on the resolved trace. -/
def Schedule.safe (p : Schedule) (ts : List DSL.Ty) : Prop :=
  ∀ sender args, sender < 2^160 → clean ts args = true → Pairwise.clean p.distinct sender args = true →
    (∀ addr access, (apply sender args (p.atSender sender args) (Deployment.initial addr access)).refund = 0) ∧
    ∀ b ∈ p.fields, b.owner.value sender args < 2^160

variable {c rt data : Bytes} {pc : Nat} {bs : Schedule} {ts : List DSL.Ty}

theorem output (ok : sees c pc (final rt.length) = true) :
    Path c ⟨[],0⟩ ⟨pc,[],rt ++ data⟩ 5 ⟨pc+4,[0,rt.length],rt ++ data⟩ ∧
    step c ⟨[],0⟩ ⟨pc+4,[0,rt.length],rt ++ data⟩ = .halt 0 false rt := by
  simp only [final,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,w⟩,z,ret,_⟩ := ok
  refine ⟨?_,Parameter.release ret rt data⟩
  refine Path.first (g := 3) (b := ⟨pc+3,[rt.length],rt ++ data⟩) (Parameter.push2 a w) (by simp) ?_
  refine Path.first (g := 2) ?_ (by simp) (.refl _)
  simp only [step,z]

/-- Exact constructor behavior for arbitrary suffixes, endowments, access
    lists and budgets. SSTORE stipend failures are covered by the deposit. -/
theorem run (ok : checked c rt ts bs = true)
    (keys : bs.safe ts)
    (data : Bytes) (sender addr value gas : Nat) (access : Deployment.AccessList)
    (caller : sender < 2^160) :
    Deployment.run (c ++ data) sender addr value gas access =
      receipt c rt ts bs data sender addr value gas access := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨valid,deposit⟩,length⟩,suffix⟩,safe⟩,jump⟩,rejects⟩,h⟩,l⟩,g⟩,pairs⟩,w⟩,f⟩ := ok
  have bad := rejectAppend data safe rejects
  have dest := of_decide_eq_true (Bool.and_eq_true_iff.mp bad).2
  have pre := entry (site.append h data) (destAppend data jump) value
  simp only [List.length_append,acceptsSize,Bool.false_eq_true,↓reduceIte,Nat.add_left_cancel_iff] at pre
  unfold receipt
  dsimp only
  split
  · next full => simp only [Deployment.run,full,true_or,↓reduceIte]
  next small =>
    have size := Nat.le_of_not_gt small
    split
    · next exactSize =>
      rw [ite_eq_left exactSize] at pre
      obtain ⟨rfl,words⟩ := exactSize
      have copied : (c ++ data).drop (Schedule.after bs.fixed bs.fields (Pairwise.after bs.distinct (after ts 24)) + 5) = rt ++ data := by
        rw [List.drop_append_of_le_length (by omega),suffix]
      have readWords := load (i := ⟨[],0⟩) (site.append l data) copied (by rw [List.length_append,words])
      have path := (pre.trans readWords).trans (screen data g dest List.drop_left words)
      split
      · next accepted =>
        rw [ite_eq_left accepted] at path
        have paired := Storage.join (Storage.Path.ofPure path) (Pairwise.screen (sender := sender)
          (addr := addr) (s := Deployment.initial addr access) data pairs dest words)
        split
        · next unique =>
          rw [ite_eq_left unique] at paired
          obtain ⟨_,writes,bound⟩ := Schedule.save (i := ⟨[],0⟩) (s := Deployment.initial addr access)
            sender addr w words
          obtain ⟨out,halt⟩ := output (rt := rt) (data := data) (site.append f data)
          have all := (paired.trans writes).trans (Storage.Path.ofPure out)
          exact Genesis.installed size valid ((keys sender _ caller accepted unique).1 addr access) (by omega) all halt gas
        · next equal =>
          rw [ite_eq_right equal] at paired
          exact Parameter.abortPlain bad (by simp) paired size gas
      · next dirty =>
        rw [ite_eq_right dirty] at path
        exact Parameter.abortWithMemory bad (by simp) path size sender addr gas access
    · next invalid =>
      rw [ite_eq_right invalid] at pre
      exact Deployment.reversion size (abort bad (by simp) (Storage.Path.ofPure pre)) gas

end FormalEVM.IR.Auto.Batch
