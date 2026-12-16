import FormalEVM.IR.Auto.Batch.Views
import FormalEVM.LP.Layout

/-! Symbolic storage getters for the Fixed API over a local ledger.
No list of addresses is ever constructed. The existing array trace checks
the bounds test; the endpoint still has the canonical address signature.
This profile certifies runtime reads on an existing book, not deployment. -/
namespace FormalEVM.IR.Auto.Batch.Accounts
open EVM DSL.Fixed Surface
set_option maxHeartbeats 700000

structure Columns (σ : Type) where
  total : σ → Nat
  balance : σ → Nat → Nat
  events : List Event := []
  limits : σ → Nat → Nat → Nat := fun _ _ _ => 0

variable {σ : Type} {cols : Columns σ} {a : σ} {s : Storage.State}
    {c : Bytes} {p : Bucket.Plan} {hs : List Header} {rows : List FixedEntry.Row}
    {labels tags : List Nat} {ts : List WP.Trace}

/-- Only the owner's balances and total supply are constrained. Existing
allowances and the other host state can coexist with the getter code. -/
structure Ready (cols : Columns σ) (a : σ) (s : Storage.State) : Prop where
  shares : s.current 1 = cols.total a
  funds : ∀ k, k < 2^160 → s.current (LP.units k) = cols.balance a k
  fits : cols.total a < 2^256
  widths : ∀ k, k < 2^160 → cols.balance a k < 2^256

theorem fromLedger {live : LP.Scope} {book : DSL.State}
    (rep : LP.Represents live s book) (valid : DSL.LP.Valid book)
    (total : cols.total a = DSL.LP.supply book)
    (balance : ∀ k, k < 2^160 → cols.balance a k = DSL.LP.balance book k) :
    Ready cols a s :=
  ⟨rep.total.trans total.symm, fun k h => (rep.funds k h).trans (balance k h).symm,
    total.symm ▸ valid.fits, fun k h => by rw [balance k h]; exact valid.balance k⟩

/-- The proposed rows depend only on arity. A separate equality must match
the full endpoint, including its body, input types and output. -/
structure Getter where
  name : String
  indexed : Bool

def propose (d : Endpoint σ) : Getter := ⟨d.header.name, !d.header.inputs.isEmpty⟩

def field (cols : Columns σ) (g : Getter) : FieldRead σ :=
  if g.indexed then array g.name 2 (2^160) .uint cols.balance
  else scalar g.name 1 .uint cols.total

def endpoint (cols : Columns σ) (g : Getter) : Endpoint σ :=
  if g.indexed then query g.name [.scalar .address] .uint
    (fun b _ k => show Flow Nat from pure (cols.balance b k))
  else scalarQuery g.name .uint cols.total

private theorem sameWidth (cols : Columns σ) (g : Getter) :
    (field cols g).endpoint.header.size = (endpoint cols g).header.size := by
  cases g with | mk name indexed => cases indexed <;> rfl

private theorem address_admit (name : String) (x : Nat) (ctx : Context) (r : Ready cols a s) :
    (endpoint cols ⟨name,true⟩).admit a ctx [x] =
      if x < 2^160 then .done {state := a, values := [cols.balance a x]} else .fail := by
  by_cases h : x < 2^160
  · simp [endpoint,Endpoint.admit,query,Header.accepts,Header.layout,Field.layout,
      DSL.Fixed.accepts,Atom.accepts,applyArgs,Field.decode,Atom.decode,
      require,Bind.bind,Pure.pure,Flow.bind,h,r.widths _ h]
  · simp [endpoint,Endpoint.admit,query,Header.accepts,Header.layout,Field.layout,
      DSL.Fixed.accepts,Atom.accepts,h]

private theorem matchesBook (g : Getter) (i : Input) (ctx : Context)
    (r : Ready cols a s) :
    wanted (field cols g) s (arg i) (Agrees (endpoint cols g) a ctx i s) := by
  obtain ⟨name,_|_⟩ := g
  · let row := scalar name 1 .uint cols.total
    apply agrees (row := row) (layout := [row]) List.mem_cons_self
    intro f mem k hk
    obtain rfl := List.mem_singleton.mp mem
    change k < 1 at hk
    obtain rfl : k = 0 := by omega
    exact ⟨r.shares,decide_eq_true r.fits⟩
  · have admitted := address_admit name (arg i) ctx r
    change if arg i < 2^160 then Surface.fetch s _ (2 + arg i) else _
    split
    next small =>
      rw [ite_eq_left small] at admitted
      exact Or.inr ⟨_,_,rfl,congrArg (write 32) (r.funds _ small),rfl,admitted⟩
    next big =>
      rw [ite_eq_right big] at admitted
      exact Or.inl ⟨rfl,rfl,rfl,admitted⟩

theorem views {gs : List Getter}
    (ok : FixedEntry.Checked c p hs rows) (scan : jumpdests c = labels)
    (bytes : Surface.check c p labels (gs.map (field cols)) tags ts = true)
    (trace : semantics (gs.map (field cols)) ts)
    (known : (gs.map (endpoint cols)).map Endpoint.header ⊆ hs)
    (wire : gs.map (fun g => FixedEntry.tag (endpoint cols g).header) = tags) :
    ∀ d ∈ gs.map (endpoint cols), View c p d (Ready cols) := by
  subst tags
  induction gs generalizing ts with
  | nil => simp
  | cons g gs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      simp only [List.map_cons, Surface.check,Surface.checkAt, Bool.and_eq_true,List.any_eq_true,
        decide_eq_true_eq,sameWidth] at bytes
      obtain ⟨⟨m,mem,⟨tag,gate⟩,path⟩,rest⟩ := bytes
      obtain ⟨body,tail⟩ := trace
      intro d hd
      rcases List.mem_cons.mp hd with rfl|later
      · apply Surface.certify ok (known (by simp)) mem tag gate
        intro a s ctx e i rep reach
        exact WP.Trace.sound scan path reach (body (WP.words i) i e s _ (matchesBook g i ctx rep))
      · exact ih (bytes := rest) tail (fun _ h => known (List.mem_cons_of_mem _ h)) _ later

def Certified (cols : Columns σ) (c : Bytes) (ds : List (Endpoint σ)) : Prop :=
  ∃ p rows, FixedEntry.Checked c p (ds.map Endpoint.header) rows ∧
    ∀ d ∈ ds, View c p d (Ready cols)

theorem certify {ds : List (Endpoint σ)}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows) (scan : jumpdests c = labels)
    (bytes : Surface.check c p labels ((ds.map propose).map (field cols)) tags ts = true)
    (trace : semantics ((ds.map propose).map (field cols)) ts)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (same : (ds.map propose).map (endpoint cols) = ds) :
    Certified cols c ds := by
  refine ⟨_,_,ok,?_⟩
  suffices ∀ d ∈ (ds.map propose).map (endpoint cols), View c p d (Ready cols) by
    rwa [same] at this
  apply views ok scan bytes trace
  · rw [same]; exact fun _ h => h
  · change (ds.map propose).map ((fun d => FixedEntry.tag d.header) ∘ endpoint cols) = tags
    rw [← List.map_map,same,wire]

end FormalEVM.IR.Auto.Batch.Accounts
