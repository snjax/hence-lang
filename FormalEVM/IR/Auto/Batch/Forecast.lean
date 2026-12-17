import FormalEVM.IR.Auto.Batch.TokenEstimates
import FormalEVM.IR.Auto.TokenSeed

/-! Execute the specification, including its token continuations, to construct
    the prediction required by a full-frame funding certificate. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

abbrev Ledger := {b : Books // ∀ x, DSL.Examples.Token.Reachable (b x)}

def replace (l : Ledger) (t : World.Address) (s : DSL.State)
    (reach : DSL.Examples.Token.Reachable s) : Ledger :=
  ⟨put l.val t s, fun x => by unfold put; split; exact reach; exact l.property x⟩

def prepare (client : World.Address) (seeds : List TokenSeed.Seed) : Option Ledger := do
  guard (client.val != 0 && !World.Calls.precompile client && !(seeds.isEmpty))
  guard (seeds.map (·.address)).Nodup
  let blank : Ledger := ⟨fun _ => DSL.Examples.Token.deployed 1,
    fun _ => DSL.Examples.Token.initial (by decide) (by decide)⟩
  seeds.foldlM (init := blank) fun l seed => do
    guard (seed.address != client && seed.address.val != 0 && !World.Calls.precompile seed.address)
    match eq : seed.initial with
    | some s => return replace l seed.address s (TokenSeed.Seed.reachable eq)
    | none => none

abbrev Footprint := List (World.Address × Token.Cell)
def keys (xs : Footprint) : Keys := fun t k => (t,k) ∈ xs
def Includes (ks : Keys) (xs : Footprint) : Prop :=
  ∀ t k, (t,k) ∈ xs → ks t k ∧ Token.Apart (ks t) k

def separated (xs : Footprint) : Bool :=
  -- Compute each Keccak slot once, outside the pairwise comparison.
  let cells := xs.map fun x => (x.1,x.2.key,x.2.slot)
  cells.all fun a => cells.all fun b =>
    decide (a.1 = b.1 → a.2.1 ≠ b.2.1 → b.2.2 ≠ a.2.2)

theorem includes {xs : Footprint} (ok : separated xs = true) : Includes (keys xs) xs := by
  simp only [separated,List.all_map,Function.comp_def] at ok
  intro t k mem
  refine ⟨mem, fun b hb => ?_⟩
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok (t,k) mem) (t,b) hb) rfl

abbrev catalog := TokenPeer.entries.map TokenPeer.interface
variable {σ : Type} {ns : List Nat} {owner t : World.Address} {l : Ledger}
  {req : Request} {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)}
  {rest : List Header} {n : Nat} {reads : Bool}

structure Plan (reads : Bool) (ns : List Nat) (owner : World.Address) (l : Ledger)
    (hs : List Header) (prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)) where
  result : DSL.Fixed.Result σ
  cells : Footprint
  closing : Ledger
  dialogue : List (Request × Nat)
  proof : ∀ ks, Includes ks cells →
    if reads then PredictedReads catalog (listed ns) ks l.val result prog hs
    else PredictedMoves (listed ns) ks owner result l.val prog hs

def Plan.query (addr : req.target = t.val) (mem : listed ns t)
    (isView : req.method.view = true) (slot : req.method ∈ catalog)
    (read : readValue req (l.val t) = some n)
    (tail : Plan reads ns owner l rest (k (.returned [n]))) :
    Plan reads ns owner l (req.method::rest) (.call req k) where
  result := tail.result
  closing := tail.closing
  dialogue := (req,n)::tail.dialogue
  cells := (readCells req).map (t,·) ++ tail.cells
  proof := by
    intro ks inc
    have seen : ∀ a ∈ readCells req, ks t a := fun a ha =>
      (inc t a (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩))).1
    have next := tail.proof ks fun u a h => inc u a (List.mem_append_right _ h)
    by_cases rd : reads = true <;> simp only [rd, ↓reduceIte] at next ⊢
    · exact .query addr mem slot seen read next
    · exact .query addr mem isView (by simpa [TokenPeer.supports, catalog] using slot) seen read next

structure Send (req : Request) where
  method : Token.Method
  call : DSL.Examples.Token.Request
  moves : IsTransferMethod method
  tag : req.method = TokenPeer.interface method
  name : call.name = (Token.method method).name
  args : call.args = req.args

def parseSend (req : Request) : Option (Send req) :=
  match eq : req.args with
  | [dst,v] =>
    if h : dst < 2^160 ∧ v < 2^256 ∧ req.method = TokenPeer.interface .transfer then
      some ⟨.transfer,.transfer ⟨dst,h.1⟩ ⟨v,h.2.1⟩,.inl rfl,h.2.2,rfl,eq.symm⟩
    else none
  | [src,dst,v] =>
    if h : src < 2^160 ∧ dst < 2^160 ∧ v < 2^256 ∧ req.method = TokenPeer.interface .transferFrom then
      some ⟨.transferFrom,.transferFrom ⟨src,h.1⟩ ⟨dst,h.2.1⟩ ⟨v,h.2.2.1⟩,
        .inr rfl,h.2.2.2,rfl,eq.symm⟩
    else none
  | _ => none

def Send.commit (s : Send req) (owner t : World.Address) (l : Ledger) : Ledger :=
  replace l t (s.call.after (l.val t) owner.val false)
    (.call (l.property t) ((s.call.exact_iff (isStatic := false) (l.property t).valid.1
      (l.property t).valid.2 owner.isLt).mpr ⟨rfl,rfl⟩))

def Plan.pay (addr : req.target = t.val) (mem : listed ns t)
    (write : req.method.view = false) (s : Send req)
    (ok : (s.call.output (l.val t) owner.val false).result = .success 1)
    (tail : Plan false ns owner (s.commit owner t l) rest (k (.returned [1]))) :
    Plan false ns owner l (req.method::rest) (.call req k) where
  result := tail.result
  closing := tail.closing
  dialogue := (req,1)::tail.dialogue
  cells := (touched owner req).map (t,·) ++ tail.cells
  proof := by
    intro ks inc
    have next := tail.proof ks fun u a h => inc u a (List.mem_append_right _ h)
    refine PredictedMoves.send (target := t) (m := s.method)
      (post := s.call.after (l.val t) owner.val false) ⟨addr, mem, s.moves, s.tag, ?_, ?_⟩ next
    · intro i e args caller
      exact coversTouched s.tag write args caller fun a ha =>
        inc t a (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
    · refine ⟨(s.call.output (l.val t) owner.val false).trace, ?_⟩
      rw [← ok, ← s.args, ← s.name]
      exact (s.call.exact_iff (isStatic := false) (l.property t).valid.1
        (l.property t).valid.2 owner.isLt).mpr ⟨rfl,rfl⟩

/-- Structural recursion on the certified schedule prevents extra or missing
    calls. A successful transfer changes the book before the next query. -/
def predict (ns : List Nat) (owner : World.Address) :
    (reads : Bool) → (l : Ledger) → (hs : List Header) →
    (prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)) → Option (Plan reads ns owner l hs prog)
  | reads, l, [], .done r => some ⟨r, [], l, [], by intro ks _; split <;> constructor⟩
  | reads, l, h::hs, .call req k => do
    -- Encoding a logical address as an ABI word must not truncate it.
    guard (req.method.accepts req.args)
    if eq : req.method = h then
      if bound : req.target < 2^160 then
        let t : World.Address := ⟨req.target,bound⟩
        if mem : t.val ∈ ns then
          if isView : req.method.view = true then
            if slot : req.method ∈ catalog then
              match val : readValue req (l.val t) with
              | some n =>
                let tail ← predict ns owner reads l hs (k (.returned [n]))
                return eq ▸ Plan.query (t := t) (k := k) rfl mem isView slot val tail
              | none => none
            else none
          else
            if mode : reads = false then
              let s ← parseSend req
              if ok : (s.call.output (l.val t) owner.val false).result = .success 1 then
                let tail ← predict ns owner false (s.commit owner t l) hs (k (.returned [1]))
                return mode.symm ▸ eq ▸ Plan.pay (t := t) (k := k) rfl mem (by simpa using isView) s ok tail
              else none
            else none
        else none
      else none
    else none
  | _, _, _, _ => none

end FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
