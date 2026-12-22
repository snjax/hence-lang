import Hence.IR.Auto.MigrationProxy
import Hence.IR.Auto.Relation.Runtime

/-! A two-source upgrade claim for a permanent column index. Only the proxy's
    administrative selector is executed here. The two installed application
    runtimes require separate proofs. -/
namespace Hence.IR.Auto.Relation
open EVM
open Proof.Account.Proxy (tag)
open Proof.Account.Proxy.Recode (Image)

/-- Increasing the limit makes rows above the old cap newly observable. -/
def Spare (before after : Nat) (m : Memory) :=
  ∀ i x, before < i → i ≤ after → Addr x → m (slot i x) = 0

def Unchanged (m t : Memory) :=
  ∀ k, index 0 ≤ k → k < 2^256 - 2^160 → t k = m k

/-- Reusable transport rule for any change outside the registry. In particular
    it preserves the allocation history even for columns that now read zero. -/
theorem Valid.transport {m t : Memory} {a : Table} {before after : Nat}
    (h : Valid before m a) (more : before ≤ after) (bound : after ≤ capacity)
    (room : Spare before after m) (same : Unchanged m t) : Valid after t a := by
  have count := same top (by decide) (by decide)
  have ids (y) (v : Addr y) : t (index y) = m (index y) :=
    same _ (by unfold index; omega) (by unfold index Addr at *; omega)
  have values (i x) (le : i ≤ after) (u : Addr x) : t (slot i x) = m (slot i x) :=
    same _ (by unfold index slot; omega) (range i u u (Nat.le_trans le bound)).2.2.2
  refine ⟨bound, count.symm ▸ Nat.le_trans h.size more, ?_, ?_, ?_, ?_, h.width⟩
  · intro y v
    rw [ids y v, count]
    exact h.bound y v
  · intro x y u v
    rw [ids x u, ids y v]
    exact h.unique x y u v
  · intro i x le u free
    rw [values i x le u]
    rw [count] at free
    by_cases ok : i ≤ before
    · exact h.clear i x ok u free
    · exact room i x (by omega) le u
  · intro x y u v
    unfold read
    rw [ids y v, values _ x (Nat.le_trans (h.bound y v) (Nat.le_trans h.size more)) u]
    exact h.exact x y u v

/-- The universal state equality includes all scalar, owner and ordered pair
    lookups. Registry validity is required in the committed, tagged state. -/
def Retains (a b : DSL.Contract) (l r : Layout) (name : String) (before after : Nat)
    (p : Migration.Plan) :=
  ∀ s, Sound a l name before s → Spare before after s.current →
    (∀ w ∈ p, Migration.Encoding.Safe (state l s) w.2) ∧
    ∀ t (e : Storage.Env), Migration.Applied p l s t →
      let u := t.store e tag 1
      u.current tag = 1 ∧ u.logs = s.logs ∧ Unchanged s.current u.current ∧
      decode r name u = decode l name s ∧ Sound b r name after u

/-- Compute the layouts from the parsed declarations, independently of the emitter. -/
def canonical (d : DSL.Contract) : Layout :=
  (d.scalars ++ d.addresses).zipIdx.map (fun (k,i) => (k, .direct i)) ++
  d.fields.zipIdx.map (fun (k,i) => (k, .bank ((i + 1) * 2^160)))

/-- An attached application can put direct names in a different order. Keep
    every declared name exactly once, with distinct byte-sized locations.
    Bank bases always follow declaration order. -/
def Placed (d : DSL.Contract) (l : Layout) : Option (List (String × Nat)) → Prop
  | none => l = canonical d
  | some xs =>
    let names := d.scalars ++ d.addresses
    xs.length = names.length ∧ names.all (fun k => (xs.map Prod.fst).contains k) = true ∧
    (xs.map Prod.fst).Nodup ∧ (xs.map Prod.snd).Nodup ∧ xs.all (·.2 < 256) = true ∧
    l = (xs.map (fun (k,i) => (k, .direct i)) ++
      d.fields.zipIdx.map (fun (k,i) => (k, .bank ((i+1) * 2^160))))

def Source (factory : Bool) (raw : List Nat) (d : DSL.Contract)
    (name : String) (cap : Nat) :=
  Version.decoded factory raw = some ⟨d,[]⟩ ∧ d.relations = [name] ∧
    if factory then FactoryClaim raw name cap else Claim raw name cap

def Upgrade (code : Bytes) (admin first second : World.Address) (gas : Nat)
    (l r : Layout) (p : Migration.Plan) (name : String) (before after : Nat)
    (factoryA factoryB : Bool) (rawA rawB : List Nat)
    (slotsA : Option (List (String × Nat)) := none)
    (slotsB : Option (List (String × Nat)) := none) : Prop :=
  ∃ (d : Image) (a b : DSL.Contract),
    d.runtime = code ∧ d.toConfig = ⟨admin,first,second,true⟩ ∧
    (10 < admin.val ∧ 10 < first.val ∧ 10 < second.val ∧
      admin ≠ first ∧ admin ≠ second ∧ first ≠ second ∧ code.length ≤ 24576) ∧
    Source factoryA rawA a name before ∧ Source factoryB rawB b name after ∧
    Retention.KeepsABI ⟨a,[]⟩ ⟨b,[]⟩ ∧ Retention.KeepsBehavior a b ∧
    Placed a l slotsA ∧ Placed b r slotsB ∧ a.fields = b.fields ∧
    a.invariants = b.invariants ∧ a.addresses = b.addresses ∧
    Retention.includes a.scalars b.scalars = true ∧
    (0 < before ∧ before ≤ after ∧ after ≤ capacity) ∧
    (BankLayout a l ∧ BankLayout b r) ∧ Migration.Checked p l r ∧
    Migration.Isolated a l ∧ Migration.Isolated b r ∧
    Migration.Activates p l d gas ∧
    (∀ (i : Input) (e : Storage.Env) (s : Storage.State), EVM.read 4 i.data = Proof.Account.Proxy.selector →
      ¬ (d.admin.val = e.caller ∧ i.value = 0 ∧ s.current tag = 0) →
      Finished d.runtime i e s 2195 true [] s) ∧
    Retains a b l r name before after p

end Hence.IR.Auto.Relation
