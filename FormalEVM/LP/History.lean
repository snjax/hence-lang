import FormalEVM.LP.Certified
import FormalEVM.IR.Trace

namespace FormalEVM.LP
open EVM IR IR.Trace
open Token (Method arg)

def pairOf (q : Request) : Method → Option (Nat × Nat)
  | .approve => some (q.env.caller,arg q.input 4)
  | .allowance => some (arg q.input 4,arg q.input 36)
  | .transferFrom => some (arg q.input 4,q.env.caller)
  | _ => none

def active (qs : List Request) : Scope :=
  fun a b => ∃ q ∈ qs, ∃ m, Decodes m q.input ∧ pairOf q m = some (a,b)

def Covers (live : Scope) (qs : List Request) :=
  ∀ q ∈ qs, ∀ m, Decodes m q.input → Uses live q.env q.input m

theorem active_covers (qs : List Request) : Covers (active qs) qs := by
  intro q h m ok
  cases m <;> first | exact True.intro | exact ⟨q,h,_,ok,rfl⟩

/-- The state selected by the unique DSL result becomes visible only if
    execution returns normally and the enclosing frame keeps its effects. -/
def Witness (live : Scope) (st : Storage.State) (s : DSL.State) (q : Request) (next : DSL.State) :=
  let entry := q.enter st
  ((∀ m, ¬ Decodes m q.input) ∧ next = s ∧ ∃ cost, cost ≤ 124 ∧ ∀ gas,
    Storage.run code q.input q.env gas entry = Region.denied entry cost gas) ∨
  ∃ m, Decodes m q.input ∧ (∀ n, Decodes n q.input → n = m) ∧
    ∃ out t, (∀ o u, admits s q.env q.input m o u ↔ (o,u) = (out,t)) ∧
      Realizes live q.env q.input m entry s (out,t) ∧
      next = if kept q.commit (q.response st code) then t else s

inductive Audit (live : Scope) : Storage.State → DSL.State → List Request → DSL.State → Prop where
  | nil {st s} : DSL.LP.Valid s → Represents live st s → Audit live st s [] s
  | cons {st s q qs next last} : DSL.LP.Valid s → Represents live st s →
      Witness live st s q next → q.response st code ≠ .unsupported →
      Audit live (applyCall code st q) next qs last → Audit live st s (q :: qs) last

variable {live : Scope} {st : Storage.State} {s : DSL.State}

private theorem one (v : DSL.LP.Valid s) (rep : Represents live st s) (sep : Separate live)
    (q : Request) (h : q.env.caller < 2^160)
    (use : ∀ m, Decodes m q.input → Uses live q.env q.input m) :
    ∃ next, Witness live st s q next ∧ q.response st code ≠ .unsupported ∧
      DSL.LP.Valid next ∧ Represents live (applyCall code st q) next := by
  have ready := rep.same (q.current st)
  rcases matches_call h v ready sep use with ⟨m,ok,uniq,out,t,spec,run⟩ | ⟨bad,cost,lim,run⟩
  · refine ⟨_,.inr ⟨m,ok,uniq,out,t,spec,run,rfl⟩,?_⟩
    cases run with
    | success _ valid after _ done =>
      obtain ⟨_,need,_,_,eq⟩ := done
      by_cases gas : q.gas < need
      · simp only [Request.response,applyCall,Storage.run,eq,gas,↓reduceIte,kept,ite_self,
          Bool.false_eq_true]
        exact ⟨by simp,v,ready⟩
      cases keep : q.commit <;> simp only [Request.response,applyCall,Storage.run,eq,gas,↓reduceIte,kept,
        keep,Bool.false_eq_true]
      · exact ⟨by simp,v,ready⟩
      · exact ⟨by simp,valid,after⟩
    | failure done =>
      obtain ⟨_,need,_,_,eq⟩ := done
      by_cases gas : q.gas < need <;> simp only [Request.response,applyCall,Storage.run,eq,gas,↓reduceIte,
        kept,ite_self,Bool.false_eq_true] <;> exact ⟨by simp,v,ready⟩
    | staticViolation _ eq =>
      simp only [Request.response,applyCall,Storage.run,eq,kept,ite_self,Bool.false_eq_true,↓reduceIte]
      exact ⟨by simp,v,ready⟩
  · refine ⟨s,.inl ⟨bad,rfl,cost,lim,run⟩,?_⟩
    by_cases gas : q.gas < cost <;>
      simp only [Request.response,applyCall,run,Region.denied,gas,↓reduceIte,ite_self] <;>
      exact ⟨by simp,v,ready⟩

theorem history (v : DSL.LP.Valid s) (rep : Represents live st s) (sep : Separate live)
    (qs : List Request) (h : ∀ q ∈ qs, q.env.caller < 2^160) (use : Covers live qs) :
    ∃ last, Audit live st s qs last ∧ DSL.LP.Valid last ∧
      Represents live (qs.foldl (applyCall code) st) last := by
  induction qs generalizing st s with
  | nil => exact ⟨s,.nil v rep,v,rep⟩
  | cons q qs ih =>
    obtain ⟨next,w,covered,valid,ready⟩ := one v rep sep q (h q (by simp)) (use q (by simp))
    obtain ⟨last,a,u,r⟩ := ih valid ready (fun j k => h j (List.mem_cons_of_mem q k))
      (fun j k => use j (List.mem_cons_of_mem q k))
    exact ⟨last,.cons v rep w covered a,u,r⟩

/-- Only actual keys requested by decoded calls can witness a collision.
    These are *tagged slots*. Equality of full Keccak digests is not required. -/
def Alias (qs : List Request) :=
  ∃ a b c d, active qs a b ∧ active qs c d ∧ limit a b = limit c d ∧ (a,b) ≠ (c,d)

theorem separated {qs : List Request} (safe : ¬ Alias qs) : Separate (active qs) := by
  intro a b c d p q eq
  have pair : (a,b) = (c,d) := Classical.byContradiction fun ne => safe ⟨a,b,c,d,p,q,eq,ne⟩
  exact Prod.mk.inj pair

/-- The original standalone image has no issuer. Arbitrary issued states
    of the embedded component are covered separately by history. -/
theorem lifetime (sender addr gas : Nat) (access : Deployment.AccessList)
    (enough : 166347 + Deployment.accessFee access ≤ gas)
    (qs : List Request) (env : ∀ q ∈ qs, q.env.self = addr ∧ q.env.caller < 2^160) :
    let st := Deployment.initial addr access
    Deployment.run init sender addr 0 gas access =
      .created code st (166347 + Deployment.accessFee access) ∧
    ((∃ last, Audit (active qs) st DSL.empty qs last ∧ DSL.LP.Valid last ∧
        Represents (active qs) (qs.foldl (applyCall code) st) last) ∨ Alias qs) := by
  obtain ⟨boot,rep,v⟩ := deploy sender addr access gas enough (active qs)
  refine ⟨boot,?_⟩
  by_cases clash : Alias qs
  · exact .inr clash
  exact .inl (history v rep (separated clash) qs (fun q h => (env q h).2) (active_covers qs))

end FormalEVM.LP
