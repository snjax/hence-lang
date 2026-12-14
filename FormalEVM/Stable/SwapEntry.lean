import FormalEVM.Stable.SwapStorage
import FormalEVM.DSL.Examples.StableGuard

namespace FormalEVM.Stable.Trade
open World World.Execution World.Calls DSL.Examples.Stable
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

variable {j : State} {f : Frame} {p q : Process} {s : DSL.State}
  {d : Route} {k : Scopes} {z : System} {a b : Nat}

def dx (f : Frame) := arg (Pure.input f) 4
def minimum (f : Frame) := arg (Pure.input f) 36
def message (f : Frame) (s : DSL.State) : DSL.Context :=
  {args := [dx f,minimum f],sender := f.sender.val,read := s,static := f.readOnly}

def Allowed (d : Route) (s : DSL.State) (f : Frame) :=
  f.sender.val ≠ 257 ∧ Setup.Allowed d s (Pure.input f)

private theorem accepted (ok : Decodes (swap d) (Pure.input f)) (s : DSL.State) :
    (Terms.method d).toSignature.accepts (message f s).args = true := by
  rw [←swap_method]
  cases d <;> exact ok.2.2

theorem guards (rep : StorageRep (project j f.owner) s) (d : Route) :
    (Terms.method d).passes (message f s) = true ↔ Allowed d s f := by
  have lim : d.y s < 2^256 :=
    Nat.lt_trans (rep.balance _ d.wireOut) (by decide)
  exact ⟨permitted (Setup.amountBound _) lim,by rintro ⟨other,_,_,priced⟩; exact passed priced other⟩

private theorem failedRequest {why : DSL.Failure} (pre : Valid s)
    (ran : (Terms.method d).execute (message f s) [] = some {result := .failure why}) :
    DSL.Examples.Stable.admits d.name (message f s) [] {result := .failure why} s := by
  refine ⟨DSL.Examples.Stable.checked,by simp [message,DSL.Ty.fits,f.sender.isLt],pre.1,?_⟩
  rw [Terms.lookup]
  exact ⟨_,ran,rfl,rfl⟩

theorem denied (ok : Decodes (swap d) (Pure.input f)) (rep : StorageRep (project j f.owner) s)
    (pre : Valid s) (bad : ¬ Allowed d s f) :
    DSL.Examples.Stable.admits d.name (message f s) [] {result := .failure .empty} s :=
  failedRequest pre (DSL.Method.reject (accepted ok s)
    (Bool.eq_false_iff.mpr (fun pass => bad ((guards rep d).mp pass))))

theorem staticSpec (ok : Decodes (swap d) (Pure.input f)) (rep : StorageRep (project j f.owner) s)
    (pre : Valid s) (good : Allowed d s f) (ro : f.readOnly = true) :
    DSL.Examples.Stable.admits d.name (message f s) [] {result := .failure .staticViolation} s :=
  failedRequest pre (DSL.Method.static_reject (rs := (Terms.method d).rest.tail)
    (accepted ok s) ((guards rep d).mpr good) rfl ro)

structure Reach (j : State) (f : Frame) (cost : Nat) (p : Process) : Prop where
  path : cost ≤ f.gas → Path (start j f) p
  low : f.gas < cost → eval j (start j f) = some ⟨j,.exception,0,[]⟩
  gas : p.env.gas = f.gas - cost
  seen : p.observations = []

theorem Reach.more (h : Reach j f a p) (seg : Straight p b q) : Reach j f (a+b) q := by
  have gas := h.gas
  refine ⟨fun enough => (h.path (by omega)).trans (seg.path (by omega)),?_,
    by rw [seg.gas,gas,Nat.sub_sub],seg.seen.trans h.seen⟩
  intro low
  by_cases short : f.gas < a
  · exact h.low short
  have last := seg.low (by omega) j
  rw [h.seen] at last
  exact h.path (by omega) j _ last

def Rejects (j : State) (f : Frame) := ∃ cost, run j f =
  if f.gas < cost then some ⟨j,.exception,0,[]⟩ else some ⟨j,.reverted [],f.gas-cost,[]⟩

theorem Reach.reject {stack : List Nat} {mem : EVM.Bytes} (h : Reach j f a p)
    (loc : AtPool f) (installed : image p = code) (cpu : p.cpu = ⟨54,stack,mem⟩)
    (small : stack.length ≤ 1022) : Rejects j f := by
  have tail := revertEmpty installed cpu small j
  rw [h.gas,h.seen] at tail
  refine ⟨a+5,?_⟩
  rw [run,loc.native]
  change eval j (start j f) = _
  by_cases low : f.gas < a
  · rw [ite_eq_left (by omega)]; exact h.low low
  have path := h.path (Nat.le_of_not_gt low)
  rw [Nat.sub_sub] at tail
  split
  · next bad => rw [ite_eq_left (by omega : f.gas-a < 5)] at tail; exact path j _ tail
  · next good => rw [ite_eq_right (by omega : ¬ f.gas-a < 5)] at tail; exact path j _ tail

def checked (j : State) (f : Frame) (d : Route) := Setup.checked (pricing j f d) d

theorem through (h : Linked k j z) (loc : AtPool f) (free : Free j f)
    (dec : Decodes (swap d) (Pure.input f)) :
    Reach j f (setupCost d + 45) (checked j f d) := by
  have lead := beginPrice (h.image loc) free dec
  have prefixPath : Reach j f (setupCost d) (pricing j f d) := ⟨lead.1,lead.2,rfl,rfl⟩
  exact prefixPath.more (Setup.check (show image (pricing j f d) = code from h.image (f := f) loc) rfl)

def mem (d : Route) (s : DSL.State) (n v dl : Nat) (tail : List Nat) :=
  Setup.memory d s n v (cell s d.input) (cell s d.output) dl tail

def stage (j : State) (f : Frame) (d : Route) (s : DSL.State) (v g dl : Nat) (tail : List Nat) :=
  applyStorage (checked j f d) g ⟨1129,[0,1],mem d s (dx f) v dl tail⟩
    (Setup.touched d (project j f.owner))

theorem stageLinked (h : Linked k j z) (f : Frame) (d : Route) (v g dl : Nat) (tail : List Nat) :
    Linked k (stage j f d z.pool v g dl tail).journal z :=
  h.rebase (congrArg (·.ledger) (patch_project j f.owner))

theorem entered (h : Linked k j z) (loc : AtPool f) (free : Free j f)
    (dec : Decodes (swap d) (Pure.input f)) :
    (¬ Allowed d z.pool f ∧ Rejects j f) ∨
    ∃ r v g dl tail, f.sender.val ≠ 257 ∧ Priced d z.pool (dx f) (minimum f) r v ∧
      ∀ gas, Reach j {f with gas} (setupCost d + 45 + g)
        (stage j {f with gas} d z.pool v g dl tail) := by
  have lead := through h loc free dec
  have cpu : (checked j f d).cpu =
      ⟨if Setup.Good f then 565 else 54,[d.input,d.output,d.third],[]⟩ := by
    rw [← Setup.decision loc.fixed]; rfl
  by_cases good : Setup.Good f
  · have rep := h.rep loc
    rcases Setup.quote d (Pure.input f) (context j f) rep h.valid good.2.1 good.2.2 with
      ⟨bad,g,stack,m,final,small,path⟩|⟨r,v,g,dl,tail,priced,path⟩
    · rw [ite_eq_left good] at cpu
      rw [← h.image loc] at path
      have part : Straight (checked j f d) g
          (applyStorage (checked j f d) g ⟨54,stack,m⟩ final) := by
        apply Straight.storage
        rw [cpu]; exact path
      exact .inl ⟨fun a => bad a.2,(lead.more part).reject loc (h.image (f := f) loc) rfl (by omega)⟩
    · rw [rep.coin _ d.wireIn,rep.coin _ d.wireOut,← h.image loc] at path
      refine .inr ⟨r,v,g,dl,tail,good.1,priced,?_⟩
      intro gas
      have base := through (f := {f with gas}) (d := d) h ⟨loc.owner,loc.target⟩ free dec
      apply base.more
      apply Straight.storage
      have ready : (checked j {f with gas} d).cpu = Setup.start d := by
        rw [ite_eq_left good] at cpu; exact cpu
      rw [ready]; exact path
  · rw [ite_eq_right good] at cpu
    exact .inl ⟨by rintro ⟨other,_,_,q⟩; exact good ⟨other,q.positive,q.limit⟩,
      lead.reject loc (h.image (f := f) loc) cpu (by simp)⟩

end FormalEVM.Stable.Trade
