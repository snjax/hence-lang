import FormalEVM.Proof.Inventory.History
import FormalEVM.Proof.Inventory.Compile
import FormalEVM.Proof.Inventory.Boot
import FormalEVM.DSL.Inventory.Source

namespace FormalEVM.Proof.Inventory
open EVM DSL.Inventory

/-- Exact init execution for arbitrary value, budget and access list. In
    particular no optimizer may skip creating the contract on all inputs. -/
def Constructor (d : Scheme) (r : Representation) (creation runtime : Bytes) :=
  ∀ addr access, ∃ (fee : Nat) (s : Storage.State), r.models s (init d) ∧
    ∀ sender value gas,
      let intrinsic := Deployment.base creation + Deployment.accessFee access
      Deployment.run creation sender addr value gas access =
        if value = 0 then Deployment.install gas intrinsic
          (intrinsic + fee + Deployment.deposit runtime) runtime s
        else Deployment.reject gas intrinsic (intrinsic + 22) []

def Lifetime (d : Scheme) (r : Representation) (creation runtime : Bytes) :=
  ∀ sender addr value gas access code s price,
    sender < 2^160 →
    Deployment.run creation sender addr value gas access = .created code s price →
      value = 0 ∧ code = runtime ∧ price ≤ gas ∧
      (∀ out t, d.contract.initializes sender [] out t ↔
        out = {result := .success 0} ∧ t = init d) ∧
      ∀ calls : List Request, (∀ q ∈ calls, q.env.Valid) →
        ∃ last, Audit d r code s (init d) calls last ∧ Good d last ∧
          r.models (calls.foldl (applyCall code) s) last

structure Certified (raw : List Nat) (d : Scheme) (r : Representation)
    (creation runtime : Bytes) : Prop where
  source : Translation raw d
  constructorRun : Constructor d r creation runtime
  feasible : ∀ sender addr access, ∃ gas s,
    Deployment.run creation sender addr 0 gas access = .created runtime s gas
  methods : Refines d r runtime
  lifetime : Lifetime d r creation runtime

variable {d : Scheme} {r : Representation} {raw : List Nat} {creation runtime : Bytes}

theorem certify (src : Translation raw d) (boot : Constructor d r creation runtime)
    (methods : Refines d r runtime) (refresh : Refreshable r)
    (good : ∀ s st, r.models s st → Good d st) :
    Certified raw d r creation runtime := by
  refine ⟨src,boot,?_,methods,?_⟩
  · intro sender addr access
    obtain ⟨fee,s,_,run⟩ := boot addr access
    refine ⟨Deployment.base creation + Deployment.accessFee access + fee + Deployment.deposit runtime,
      s,?_⟩
    rw [run]
    simp only [↓reduceIte,Deployment.install,Nat.lt_irrefl]
    rw [ite_eq_right (by omega)]
  · intro sender addr value gas access code s price valid deployed
    obtain ⟨fee,t,model,run⟩ := boot addr access
    rw [run] at deployed
    dsimp only [Deployment.install,Deployment.reject] at deployed
    split at deployed
    · next zero =>
      split at deployed
      · contradiction
      split at deployed
      · contradiction
      next enough =>
        cases deployed
        refine ⟨zero,rfl,Nat.le_of_not_lt enough,fun _ _ => initializes src.valid valid,?_⟩
        intro qs allowed
        obtain ⟨last,audit,final⟩ := history methods refresh model qs allowed
        exact ⟨last,audit,good _ _ final,final⟩
    · split at deployed <;> first | contradiction | split at deployed <;> contradiction

theorem directBoot {slot : String → Nat} (ok : d.Valid) (l : Layout d slot)
    (boot : Boot.checked d slot creation runtime = true) :
    Constructor d (direct d slot) creation runtime :=
  fun addr access => ⟨Boot.cost d slot runtime addr access,Boot.post d slot addr access,
    Boot.models ok l addr access,fun sender value gas =>
      Boot.run ok l boot sender addr value gas access⟩

theorem standard {slot : String → Nat} {table : Table} (src : Translation raw d)
    (l : Layout d slot) (boot : Boot.checked d slot creation runtime = true)
    (methods : checked d slot runtime table = true) :
    Certified raw d (direct d slot) creation runtime :=
  certify src (directBoot src.valid l boot) (compile src.valid l methods)
    (refreshDirect d slot) (fun _ _ h => h.2.1)

end FormalEVM.Proof.Inventory
