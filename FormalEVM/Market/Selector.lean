import FormalEVM.Market.Operation

namespace FormalEVM.Market
open World World.Execution IR
open DSL.Exchange.Full (program)
open IR.ServiceRoute (route)
set_option maxRecDepth 32000
set_option maxHeartbeats 600000

namespace Operation

private theorem inject {α β : Type} {g : α → β} {l : List α} {x y : α}
    (unique : (l.map g).Nodup) (hx : x ∈ l) (hy : y ∈ l) (eq : g x = g y) : x = y := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact (unique.1 (List.mem_map.mpr ⟨y,hy',eq.symm⟩)).elim
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact (unique.1 (List.mem_map.mpr ⟨x,hx',eq⟩)).elim
    exact ih unique.2 hx' hy'

private theorem injectMap {α β γ : Type} {l : List α} {xs : List β} {f : α → β}
    {g : β → γ} {x y : α} (e : l.map f = xs) (tags : (xs.map g).Nodup)
    (hx : x ∈ l) (hy : y ∈ l) (same : g (f x) = g (f y)) : x = y := by
  rw [← e,List.map_map] at tags
  exact inject tags hx hy same

theorem unique {x y : Operation} (same : x.row.tag = y.row.tag) : x = y :=
  injectMap (g:=Bucket.Method.tag) table (GatedBucket.distinct checked).1 (members x) (members y) same

structure Hit (x : Operation) (i : EVM.Input) : Prop where
  long : 4 ≤ i.data.length
  same : Region.sig i = x.row.tag
  picked : Bucket.select plan i = some x.row

variable {x : Operation} {i : EVM.Input}

theorem hit (same : Region.sig i = x.row.tag) : Hit x i := by
  have picked := (GatedBucket.selected checked).mpr ⟨known x,same⟩
  exact ⟨GatedBucket.longEnough checked picked,same,picked⟩

theorem Hit.unique {y : Operation} (h : Hit x i) (g : Hit y i) : x = y :=
  Operation.unique (h.same.symm.trans g.same)

theorem Hit.named (h : Hit x i) (xs : List Nat) :
    route program i = (.named x.endpoint.name,xs) ↔
    DSL.Service.decode x.endpoint.types ((i.data.drop 4).map UInt8.toNat) = some xs := by
  rw [GatedService.selected_iff checked wired DSL.Exchange.Full.valid (listed x)]
  exact and_iff_right ⟨x.row,h.picked,rfl⟩

theorem Hit.invalid (h : Hit x i) :
    route program i = (.invalid,[]) ↔
    DSL.Service.decode x.endpoint.types ((i.data.drop 4).map UInt8.toNat) = none :=
  GatedService.malformed_iff checked wired (listed x) h.picked rfl

theorem Hit.base {m : Exchange.Method} (h : Hit (.base m) i) :
    Region.sig i = (arm m).tag :=
  h.same.trans ((Exchange.selectors m).trans (Market.listed m).2.symm)

theorem Hit.execution {j : State} {f : Frame} (h : Hit x (Pure.input f))
    (native : Calls.precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code) :
    run j f = continueAt j f x.pc := by
  have jump := chosen (m:=x.row) img native (known x) h.same
  rw [show x.row.pc = x.pc from rfl] at jump
  exact jump

end Operation

/-- A complete input partition, including arbitrary short or trailing bytes.
    It needs neither a state representation nor an assumption about the caller. -/
inductive Selection (j : State) (f : Frame) : Prop where
  | locked (busy : Gate.locked j f.owner) (stop : run j f = some (Gate.refusal j f.gas))
  | empty (free : j.ledger.state.transient f.owner 0 = 0) (zero : f.data = [])
      (spec : route program (Pure.input f) = (.empty,[])) (go : run j f = continueAt j f 2198)
  | unknown (free : j.ledger.state.transient f.owner 0 = 0) (nonempty : f.data ≠ [])
      (miss : Bucket.select plan (Pure.input f) = none)
      (spec : route program (Pure.input f) = (.invalid,[]))
      (stop : run j f = Gate.rejected j (start j f) (GatedBucket.fee plan f + 5))
  | selected (free : j.ledger.state.transient f.owner 0 = 0) (x : Operation)
      (hit : x.Hit (Pure.input f)) (go : run j f = continueAt j f x.pc)

theorem selection {j : State} {f : Frame} (native : Calls.precompile f.codeAt = false)
    (img : j.ledger.code f.codeAt = code) : Selection j f := by
  by_cases free : j.ledger.state.transient f.owner 0 = 0
  · by_cases zero : f.data = []
    · have h := receive img native zero
      exact .empty free zero h.1 h.2
    cases sel : Bucket.select plan (Pure.input f) with
    | none =>
      have h := unknown img native free zero sel
      exact .unknown free zero sel h.1 h.2
    | some m =>
      obtain ⟨member,same⟩ := (GatedBucket.selected checked).mp sel
      rw [← Operation.table] at member
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp member
      have hit := Operation.hit (x:=x) same
      exact .selected free x hit (hit.execution native img)
  · have gate : Gate.Installed (j.ledger.code f.codeAt) reject := img.symm ▸ installed
    exact .locked free (gate.run_locked native free)

end FormalEVM.Market
