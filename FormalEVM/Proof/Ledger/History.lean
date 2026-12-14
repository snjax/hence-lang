import FormalEVM.Proof.Ledger.Observation

namespace FormalEVM.Proof.Ledger
open EVM IR IR.Trace IR.Ledger DSL.Ledger
open Token (arg)

def pair (q : Request) : Op → Option (Nat × Nat)
  | .approve => some (q.env.caller,arg q.input 4)
  | .allowance => some (arg q.input 4,arg q.input 36)
  | .spend => some (arg q.input 4,q.env.caller)
  | _ => none

/-- The only key-separation assumption is on actual allowance pairs
    requested by this history. Addresses themselves may be equal. -/
def active (d : Scheme) (qs : List Request) : LP.Scope :=
  fun a b => ∃ q ∈ qs, ∃ m, Accepts d q.input m ∧ pair q m.op = some (a,b)

def Covers (d : Scheme) (live : LP.Scope) (qs : List Request) :=
  ∀ q ∈ qs, ∀ m, Accepts d q.input m → LP.Uses live q.env q.input (action m.op)

theorem active_covers (d : Scheme) (qs : List Request) : Covers d (active d qs) qs := by
  intro q h m legal
  cases k : m.op <;> first | exact True.intro | exact ⟨q,h,m,legal,by rw [k]; rfl⟩

/-- Read the actual log deltas for each frame, even across transaction boundaries. -/
def entries (c : Bytes) (st : Storage.State) : List Request → List DSL.Effect
  | [] => []
  | q :: qs =>
    let t := applyCall c st q
    recorded q.env.self (q.enter st) t ++ entries c t qs

def covered (c : Bytes) (st : Storage.State) : List Request → Prop
  | [] => True
  | q :: qs => q.response st c ≠ .unsupported ∧ covered c (applyCall c st q) qs

theorem history {d : Scheme} {c : Bytes} {live : LP.Scope} {st : Storage.State}
    {s : DSL.State} (ok : d.check = true) (runtime : Runtime d c) (v : DSL.LP.Valid s)
    (fixed : d.Fixed s) (r : LP.Represents live st s) (sep : LP.Separate live)
    (qs : List Request) (who : ∀ q ∈ qs, q.env.caller < 2^160) (use : Covers d live qs) :
    covered c st qs ∧ ∃ t, DSL.LP.Valid t ∧ d.Fixed t ∧
      LP.Represents live (qs.foldl (applyCall c) st) t ∧ Journal.Explains s (entries c st qs) t := by
  induction qs generalizing st s with
  | nil => exact ⟨True.intro,_,v,fixed,r,Journal.empty _⟩
  | cons q qs ih =>
    obtain ⟨ran,next,w,f,rep,x⟩ := observe ok runtime v fixed r sep (who q (by simp)) (use q (by simp))
    obtain ⟨rest,t,v',f',r',y⟩ := ih w f rep (fun p h => who p (List.mem_cons_of_mem q h))
      (fun p h => use p (List.mem_cons_of_mem q h))
    exact ⟨⟨ran,rest⟩,t,v',f',r',x.append y⟩

/- Balances and supply have injective keys, regardless of the hash used
   for allowances. Each method consults at most one allowance pair. -/
private theorem onePair {raw d initcode rt} (cert : Package raw d initcode rt) (q : Request) :
    LP.Separate (active d [q]) := by
  intro a b x y p r _
  obtain ⟨q₁,h₁,m,hm,km⟩ := p
  obtain ⟨q₂,h₂,n,hn,kn⟩ := r
  obtain rfl := List.mem_singleton.mp h₁
  obtain rfl := List.mem_singleton.mp h₂
  obtain rfl := cert.unique _ _ _ hm hn
  exact Prod.mk.inj (Option.some.inj (km.symm.trans kn))

private theorem widen {live extra : LP.Scope} {e : Storage.Env} {i : Input} {m : Token.Method}
    (sub : ∀ a b, live a b → extra a b) (h : LP.Uses live e i m) : LP.Uses extra e i m := by
  cases m <;> first | exact True.intro | exact sub _ _ h

/-- Observe an additional slot using the same call. If the slot aliases
    an active key, its bound follows from the active key's own observation.
    Otherwise both keys can be represented in one model. -/
private theorem bounded {d : Scheme} {rt : Bytes} {q : Request} {st : Storage.State}
    {s : DSL.State} {live : LP.Scope} (sep : LP.Separate live)
    (watch : ∀ ext : LP.Scope, LP.Separate ext → (∀ a b, live a b → ext a b) →
      Observation d rt ext st s q) (a b : Nat) :
    (applyCall rt st q).current (LP.limit a b) < 2^256 := by
  by_cases used : ∃ x y, live x y ∧ LP.limit a b = LP.limit x y
  · obtain ⟨x,y,h,eq⟩ := used
    obtain ⟨_,_,v,_,rep,_⟩ := watch live sep (fun _ _ z => z)
    rw [eq,rep.limits x y h]
    exact v.limits _ _
  let ext : LP.Scope := fun x y => live x y ∨ (x = a ∧ y = b)
  have separate : LP.Separate ext := by
    intro x y u v p r eq
    rcases p with h | ⟨rfl,rfl⟩ <;> rcases r with j | ⟨rfl,rfl⟩
    · exact sep h j eq
    · exact (used ⟨_,_,h,eq.symm⟩).elim
    · exact (used ⟨_,_,j,eq⟩).elim
    exact ⟨rfl,rfl⟩
  obtain ⟨_,_,v,_,rep,_⟩ := watch ext separate (fun _ _ z => .inl z)
  rw [rep.limits a b (.inr ⟨rfl,rfl⟩)]
  exact v.limits _ _

private def refresh (st : Storage.State) (s : DSL.State) : DSL.State
  | .relation "limit" a b => st.current (LP.limit a b)
  | k => s k

/-- Here the logical allowance input of each call is read afresh from
    storage. This establishes balance accounting even with colliding limits,
    without claiming authorization or allowance isolation across calls. -/
theorem Package.accounting {raw d initcode rt} (cert : Package raw d initcode rt)
    {st : Storage.State} {s : DSL.State} (v : DSL.LP.Valid s)
    (fixed : d.Fixed s) (r : LP.Represents (fun _ _ => True) st s)
    (qs : List Request) (who : ∀ q ∈ qs, q.env.caller < 2^160) :
    covered rt st qs ∧ ∃ t, DSL.LP.Valid t ∧ d.Fixed t ∧
      LP.Represents (fun _ _ => True) (qs.foldl (applyCall rt) st) t ∧
      Journal.Explains s (entries rt st qs) t := by
  induction qs generalizing st s with
  | nil => exact ⟨True.intro,_,v,fixed,r,Journal.empty _⟩
  | cons q qs ih =>
    have watch : ∀ ext : LP.Scope, LP.Separate ext → (∀ a b, active d [q] a b → ext a b) →
        Observation d rt ext st s q := by
      intro ext sep sub
      have narrower : LP.Represents ext st s := ⟨r.total,r.funds,fun a b _ => r.limits a b trivial⟩
      exact observe cert.translation.checked cert.runtime v fixed narrower sep (who q (by simp))
        (fun m ok => widen sub (active_covers d [q] q (by simp) m ok))
    have sep := onePair cert q
    obtain ⟨ran,t,w,f,rep,law⟩ := watch (active d [q]) sep (fun _ _ z => z)
    let u := refresh (applyCall rt st q) t
    have valid : DSL.LP.Valid u := ⟨w.issued,w.fits,bounded sep watch⟩
    have funds : LP.Represents (fun _ _ => True) (applyCall rt st q) u :=
      ⟨rep.total,rep.funds,fun _ _ _ => rfl⟩
    have tx : Journal.Explains s (recorded q.env.self (q.enter st) (applyCall rt st q)) u :=
      ⟨law.supply,law.standard,law.balance⟩
    obtain ⟨rest,last,v',f',r',tail⟩ := ih valid f funds (fun p h => who p (List.mem_cons_of_mem q h))
    exact ⟨⟨ran,rest⟩,last,v',f',r',tx.append tail⟩

/-- Statement in terms of the source, creation and runtime bytes, raw requests,
    persistent slots and amounts read from event data. No caller-supplied DSL
    witness, successful-call or per-frame gas hypothesis is needed. -/
structure Observed (raw : List Nat) (d : Scheme) (initcode rt : Bytes) : Prop where
  source : Translation raw d
  history : ∀ sender addr gas access, sender < 2^160 →
    Deployment.base initcode + Deployment.accessFee access +
      cost d rt sender addr access + Deployment.deposit rt ≤ gas →
    ∀ qs : List Request, (∀ q ∈ qs, q.env.self = addr ∧ q.env.caller < 2^160) →
    let start := post d sender addr access
    let last := qs.foldl (applyCall rt) start
    let log := entries rt start qs
    (∃ used, Deployment.run initcode sender addr 0 gas access =
      .created rt start used ∧ used ≤ gas) ∧
    covered rt start qs ∧ last.current 1 = d.amount ∧
    ∀ a, a < 2^160 → last.current (LP.units a) + (log.map (Journal.sentBy a)).sum =
      (if sender = a then d.amount else 0) + (log.map (Journal.receivedBy a)).sum

theorem Package.observed {raw : List Nat} {d : Scheme} {initcode rt : Bytes}
    (cert : Package raw d initcode rt) : Observed raw d initcode rt := by
  refine ⟨cert.translation,?_⟩
  intro sender addr gas access who enough qs env
  obtain ⟨used,created,paid,_,valid,fixed,rep⟩ := cert.installed who enough
  obtain ⟨ran,t,_,_,final,law⟩ := cert.accounting valid fixed (rep _) qs (fun q h => (env q h).2)
  refine ⟨⟨used,created,paid⟩,ran,?_,?_⟩
  · rw [final.total,law.supply,initial,DSL.LP.supply_mint]
    simp [DSL.LP.supply,DSL.empty]
  · intro a addr
    rw [final.funds a addr,law.balance,initial,DSL.LP.balance_mint]
    simp [DSL.LP.balance,DSL.empty]

end FormalEVM.Proof.Ledger
