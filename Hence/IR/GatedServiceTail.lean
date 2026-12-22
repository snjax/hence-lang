import Hence.IR.GatedService
import Hence.World.TailBody

/-! Static calldata through a transient gate and a selector table. The only
length-sensitive part before the body is a checked PUSH1/CALLDATASIZE/LT.
The continuation includes any value check and its rejection path. -/
namespace Hence.IR.GatedService
open EVM DSL.Service World.Execution
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def TailIndependent (code : Bytes) (p : Program) : Prop :=
  ∀ {j : State} {f : World.Frame} {e : Endpoint}, j.ledger.code f.codeAt = code →
    e ∈ p.endpoints → read 4 f.data = ServiceRoute.tag e →
    4 + 32 * e.types.length ≤ f.data.length →
    ∀ bs : Bytes, run j f = run j {f with data := f.data ++ bs}

private def valueCheck (code : Bytes) (pc : Nat) :=
  (code[pc+2]?.getD 0).toNat == 0x34

private def lengthPC (code : Bytes) (pc : Nat) :=
  if valueCheck code pc then pc+3 else pc+2

/-- Size and first PC delegated to the graph checker. With no arguments
the whole method, including its entry, can be checked there. -/
def site (code : Bytes) (pc size : Nat) : Nat × Nat :=
  (size, if size = 4 then pc else lengthPC code pc + 4)

def prefixOK (code : Bytes) (pc size : Nat) : Bool :=
  if size = 4 then true
  else Region.sees code pc [.op 0x5b,.op 0x50] &&
    Region.sees code (lengthPC code pc) [.lit 1 size,.op 0x36,.op 0x10]

/-- Reduce the prefix against a single suffix of the image. This avoids
walking from PC zero separately for every byte in each test. -/
theorem prefixDrop (c : Bytes) (pc size : Nat) :
    prefixOK c pc size = prefixOK (c.drop pc) 0 size := by
  unfold prefixOK lengthPC valueCheck
  simp only [List.getElem?_drop, Nat.zero_add]
  split
  · rfl
  split <;> simp only [Region.sees,List.getElem?_drop,List.drop_drop,Nat.add_zero,
    Nat.zero_add,Nat.add_assoc]

private def price (code : Bytes) (pc size : Nat) :=
  if size = 4 then 0 else 3 + (if valueCheck code pc then 10 else 8)

private def arrived (code : Bytes) (pc size tag value : Nat) : EVM.Frame :=
  ⟨(site code pc size).2,
    if size = 4 then [tag] else if valueCheck code pc then [0,value] else [0],[]⟩

variable {c : Bytes} {pc size tag : Nat} {i : Input}

private theorem lengthPath {xs : List Nat} (short : xs.length ≤ 1)
    (ok : Region.sees c pc [.lit 1 size,.op 0x36,.op 0x10] = true)
    (full : size ≤ i.data.length) :
    Path c i ⟨pc,xs,[]⟩ 8 ⟨pc+4,0::xs,[]⟩ := by
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,v⟩,b,d,_⟩ := ok
  refine Path.first (Proof.Steps.push1 a v) (by simp; omega) ?_
  refine Path.first (g := 2) (b := ⟨pc+3,i.data.length::size::xs,[]⟩) ?_ (by simp; omega) ?_
  · simp only [EVM.step,b]
  refine Path.cons (g := 3) ?_ (by simp; omega) (.refl _)
  simp only [EVM.step,d,flag,Nat.not_lt_of_ge full,↓reduceIte]

private theorem prefixPath (ok : prefixOK c pc size = true) (full : size ≤ i.data.length) :
    Path c i ⟨pc,[tag],[]⟩ (price c pc size) (arrived c pc size tag i.value) := by
  by_cases zero : size = 4
  · simp only [arrived,site,price,zero,↓reduceIte]
    exact .refl _
  simp only [prefixOK,price,arrived,site,zero,↓reduceIte] at ok ⊢
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq] at head
  obtain ⟨a,b,_⟩ := head
  refine Path.trans (cost := 3) (extra := if valueCheck c pc then 10 else 8)
    (b := ⟨pc+2,[],[]⟩) ?_ ?_
  · refine Path.first (g := 1) (b := ⟨pc+1,[tag],[]⟩) ?_ (by simp) ?_
    · simp only [EVM.step,a]
    refine Path.cons (g := 2) ?_ (by simp) (.refl _)
    simp only [EVM.step,b]
  by_cases call : valueCheck c pc = true <;>
    simp only [lengthPC,call,↓reduceIte] at tail ⊢
  · refine Path.first (g := 2) (b := ⟨pc+3,[i.value],[]⟩) ?_ (by simp) ?_
    · simp only [valueCheck,beq_iff_eq] at call
      simp only [EVM.step,call]
    exact lengthPath (by simp) tail full
  · exact lengthPath (by simp) tail full

variable {q : Bucket.Plan} {m : Bucket.Method} {j : State} {f : World.Frame}

private def charge (c : Bytes) (q : Bucket.Plan) (m : Bucket.Method) (size : Nat)
    (f : World.Frame) :=
  115 + (GatedBucket.cost q (World.Pure.input f) + price c m.pc size)

private theorem charge_eq (c : Bytes) (q : Bucket.Plan) (m : Bucket.Method) (size : Nat)
    (bs : Bytes) (full : 4 ≤ f.data.length) :
    charge c q m size {f with data := f.data ++ bs} = charge c q m size f := by
  simp only [charge,GatedBucket.cost,Bucket.groupCost,GatedLinear.cost,World.Pure.input,
    Region.sig,Region.readAppend bs full]
  rfl

private theorem enterBody (ok : GatedBucket.check c q = true)
    (code : j.ledger.code f.codeAt = c) (free : j.ledger.state.transient f.owner 0 = 0)
    (mem : m ∈ q.methods) (hit : read 4 f.data = m.tag)
    (pre : prefixOK c m.pc size = true) (full : size ≤ f.data.length) :
    Gate.Linear (start j f) (charge c q m size f) (next (start j f) (charge c q m size f)
      (arrived c m.pc size m.tag f.value) j) :=
  GatedBucket.prepend ok code free
    ((GatedBucket.enter (i := World.Pure.input f) ok mem hit).trans (prefixPath (i := World.Pure.input f) pre full))

/-- Entry and completion for a static selector. No assumptions on gas, caller,
value, argument cleanliness or transient lock state are required. -/
theorem tailOfBody (ok : GatedBucket.check c q = true)
    (code : j.ledger.code f.codeAt = c) (mem : m ∈ q.methods) (hit : read 4 f.data = m.tag)
    (pre : prefixOK c m.pc size = true) (minSize : 4 ≤ size) (full : size ≤ f.data.length)
    (body : Tail.Body c size (site c m.pc size).2) (bs : Bytes) :
    run j f = run j {f with data := f.data ++ bs} := by
  let g := {f with data := f.data ++ bs}
  by_cases native : World.Calls.precompile f.codeAt = false
  · by_cases free : j.ledger.state.transient f.owner 0 = 0
    · have four := Nat.le_trans minSize full
      have tagG : read 4 g.data = m.tag := (Region.readAppend bs four).trans hit
      have fullG : size ≤ g.data.length := by simp only [g,List.length_append]; omega
      have a := enterBody (f := f) ok code free mem hit pre full
      have b := enterBody (f := g) ok code free mem tagG pre fullG
      rw [show charge c q m size g = charge c q m size f from charge_eq c q m size bs four] at b
      change run j f = run j g
      rw [World.Execution.run,World.Execution.run,native]
      change eval j (start j f) = eval j (start j g)
      by_cases paid : charge c q m size f ≤ f.gas
      · rw [a.paid paid,b.paid paid]
        exact body (p := next (start j f) (charge c q m size f)
          (arrived c m.pc size m.tag f.value) j) code rfl full j bs
      · rw [a.low (Nat.lt_of_not_ge paid),b.low (Nat.lt_of_not_ge paid)]; rfl
    · have installed := GatedBucket.installed ok
      rw [← code] at installed
      exact (installed.run_locked (f := f) native free).trans
        (installed.run_locked (f := g) native free).symm
  · have yes : World.Calls.precompile f.codeAt = true := by
      cases h : World.Calls.precompile f.codeAt <;> simp_all
    simp only [World.Execution.run,yes,↓reduceIte]

/-- A list of entry points covers a service when every endpoint has a
registered selector and the bytecode admits the corresponding ABI width. -/
theorem tailsOfSites {α : Type} {p : Program} (rows : List α)
    (ep : α → Endpoint) (pc : α → Nat) (ok : GatedBucket.check c q = true)
    (surface : (rows.map ep).Perm p.endpoints)
    (known : ∀ x, (⟨ServiceRoute.tag (ep x),pc x⟩ : Bucket.Method) ∈ q.methods)
    (prefixes : rows.all (fun x => prefixOK c (pc x) (4 + 32 * (ep x).types.length)) = true)
    (bodies : ∀ row ∈ rows.map (fun x => site c (pc x) (4 + 32 * (ep x).types.length)),
      Tail.Body c row.1 row.2) :
    TailIndependent c p := by
  intro j f e img mem hit full bs
  obtain ⟨x,member,rfl⟩ := List.mem_map.mp (surface.mem_iff.mpr mem)
  have pre := List.all_eq_true.mp prefixes _ member
  refine tailOfBody (f := f) (size := 4 + 32 * (ep x).types.length) ok img
    (known x) hit pre (Nat.le_add_right 4 _) full ?_ bs
  exact bodies (site c (pc x) (4 + 32 * (ep x).types.length))
    (List.mem_map_of_mem (f := fun x => site c (pc x) (4 + 32 * (ep x).types.length)) member)

end Hence.IR.GatedService
