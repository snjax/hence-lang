import Hence.IR.Auto.Relation.MigrationCalls
import Hence.IR.Auto.Relation.Mixed

/-! Parameterized application packages with ordinary fields and an index.
    A joint write updates the registry and a disjoint ordinary projection.
    Both phases preserve every reserved word, including the proxy tag. -/
namespace Hence.IR.Auto.Relation
open EVM

theorem protectsJoint {a l name cap} (conf : confined l = true) :
    ProtectsFrame (JointWrites l name cap) a l name cap := by
  rintro s u ⟨p,writes,frame⟩ sound k bound
  have high := intact conf frame
  rw [high k (by unfold index slot at *; omega)]
  apply writes.protected _ k bound
  intro y hy
  rw [← high (index y) (by unfold index; omega)]
  exact Nat.le_trans (sound.registry.bound y hy) sound.registry.size

def BatchPackage (raw : List Nat) (l : Layout) (name : String) (cap limit : Nat)
    (init code : Bytes) : Prop :=
  PackageWith true (fun a => ∃ entry bs, Installed raw a entry l name cap bs init code)
    raw l name cap limit init code

variable {raw a entry l name cap bs init code}
  (v : Installed raw a entry l name cap bs init code)
include v

theorem Installed.decoded : Version.decoded true raw = some ⟨a,[]⟩ := by
  simp only [Version.decoded, ite_true, v.proof.source.decoded, Option.map_some]

theorem Installed.package {limit} : BatchPackage raw l name cap limit init code := by
  have keep : Protected a l name cap code := protects (protectsJoint v.separated) v.proof.runtime
  refine ⟨a,v.decoded,⟨entry,bs,v⟩,keep,?_⟩
  intro data sender addr value gas access c s paid t caller _ ok calls
  have fresh : Preserves l (Deployment.initial addr access) s := (v.proof.fresh caller ok).2.2
  obtain ⟨_,_,accept,passed,rfl,rfl⟩ := v.proof.created caller ok
  have prior := keep (v.initializes _ _ _ _ caller accept passed).2 calls
  have bound := v.bound.2
  have free (k) (h : slot (cap+1) 0 ≤ k) : t.current k = 0 :=
    (prior.2 k h).trans (intact v.separated fresh k (by unfold index slot at *; omega))
  refine ⟨rfl,prior.1,free _ ?_,fun _ _ _ _ _ => free _ (by unfold slot; omega)⟩
  unfold slot Proof.Account.Proxy.tag modulus capacity at *
  omega

def DelegatesBatch (raw : List Nat) (l : Layout) (name : String) (cap : Nat) :=
  DelegatesWith true (JointWrites l name cap) raw l name cap

theorem Installed.delegates {version : Bool}
    (d : Proof.Account.Proxy.Config) (t : ProxyWidths.Table) (proxy : EVM.Bytes)
    (checked : BoundedRelay.check d t false proxy = true) (widths : t.check a a = true)
    (tails : Extension.Transparent a code) (iso : Migration.Isolated a l)
    (stable : Durable l) (wide : d.wide = true)
    (normal : World.Calls.precompile (if version then d.second else d.first) = false) :
    DelegatesBatch raw l name cap version code proxy d.admin d.first d.second t :=
  delegatesWith d t proxy checked widths v.decoded (protectsJoint v.separated) v.proof.runtime tails iso stable wide normal

end Hence.IR.Auto.Relation
