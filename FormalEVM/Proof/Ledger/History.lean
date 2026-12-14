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

/-- Statement in terms of the source, creation and runtime bytes, raw requests,
    persistent slots and amounts read from event data. No caller-supplied DSL
    witness, successful-call or per-frame gas hypothesis is needed. -/
structure Observed (raw : List Nat) (d : Scheme) (initcode rt : Bytes) : Prop where
  source : Translation raw d
  history : ∀ sender addr gas access, sender < 2^160 →
    Deployment.base initcode + Deployment.accessFee access +
      cost d rt sender addr access + Deployment.deposit rt ≤ gas →
    ∀ qs : List Request, (∀ q ∈ qs, q.env.self = addr ∧ q.env.caller < 2^160) →
    LP.Separate (active d qs) →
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
  intro sender addr gas access who enough qs env sep
  obtain ⟨used,created,paid,_,valid,fixed,rep⟩ := cert.installed who enough
  obtain ⟨ran,t,_,_,final,law⟩ := history cert.translation.checked cert.runtime valid fixed
    (rep _) sep qs (fun q h => (env q h).2) (active_covers d qs)
  refine ⟨⟨used,created,paid⟩,ran,?_,?_⟩
  · rw [final.total,law.supply,initial,DSL.LP.supply_mint]
    simp [DSL.LP.supply,DSL.empty]
  · intro a addr
    rw [final.funds a addr,law.balance,initial,DSL.LP.balance_mint]
    simp [DSL.LP.balance,DSL.empty]

end FormalEVM.Proof.Ledger
