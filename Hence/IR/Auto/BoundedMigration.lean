import Hence.IR.Auto.BoundedABI
import Hence.IR.Auto.MigrationAdmin

/-! The two proxy arms refer to the same configuration, width table,
    deployed code, source contracts, layouts and implementation images.
    Each Version includes its original approved bytes and creation entry. -/
namespace Hence.IR.Auto
open World.Execution Proof.Account
open EVM (Bytes read)

def BoundedMigration (code : Bytes) (admin firstAddr secondAddr : World.Address) (cap : Nat)
    (l l' : Layout) (p : Migration.Plan) (abi behavior first second : Bool)
    (raw : List Nat) (init rt : Bytes) (raw' : List Nat) (init' rt' : Bytes) : Prop :=
  let d : Proxy.Config := ⟨admin,firstAddr,secondAddr,true⟩
  ∃ (t : ProxyWidths.Table) (a b : DSL.Contract),
    BoundedABI.check d t false code a b = true ∧
    Migration.Admin.check d (some t) code = true ∧ Migration.ActivatesAt p l d code cap ∧
    Migration.Isolated a l ∧ Migration.Isolated b l' ∧
    Version raw a l init rt first ∧ Version raw' b l' init' rt' second ∧
    StorageMap a l ∧ StorageMap b l' ∧ Migrates p a l b l' ∧
    (abi = true → Retention.KeepsABI ⟨a,[]⟩ ⟨b,[]⟩) ∧
    (behavior = true → Retention.KeepsBehavior a b)

namespace BoundedMigration
open Migration
attribute [local irreducible] run eval drive
set_option maxHeartbeats 140000
set_option maxRecDepth 4000

structure Protocol (d : Proxy.Config) (t : ProxyWidths.Table) (code : Bytes) (cap : Nat)
    (a : DSL.Contract) (l : Layout) (rt : Bytes) (b : DSL.Contract) (l' : Layout) (rt' : Bytes)
    : Prop extends BoundedABI.Protocol d t false code a l rt b l' rt' where
  start : ∀ s, Typed a l false s ↔ Ready a l s
  reject : ∀ j f, WorldReady a l code j f → read 4 f.data = Proxy.selector →
    ¬ (d.admin = f.sender ∧ f.value = 0) → Gate.Tariff j f 2195 true [] (project j f.owner)
  retry : ∀ j f, WorldReady b l' code j f → Typed b l' true (project j f.owner) →
    read 4 f.data = Proxy.selector → Gate.Tariff j f 2195 true [] (project j f.owner)
  activate : ∀ j f, WorldReady a l code j f → Typed a l false (project j f.owner) →
    read 4 f.data = Proxy.selector → d.admin = f.sender → f.value = 0 →
    if f.readOnly then ∀ gas, run j {f with gas} = some ⟨j,.exception,0,[]⟩
    else ∃ u, Gate.Tariff j f cap false [] u ∧ Typed b l' true u ∧
      RetainedAcross a l b l' (project j f.owner) u ∧ u.logs = j.ledger.state.logs

theorem protocol {code admin firstAddr secondAddr cap l l' p abi behavior first second
    raw init rt raw' init' rt'}
    (cert : BoundedMigration code admin firstAddr secondAddr cap l l' p abi behavior first second
      raw init rt raw' init' rt') :
    let d : Proxy.Config := ⟨admin,firstAddr,secondAddr,true⟩
    ∃ (t : ProxyWidths.Table) (a b : DSL.Contract),
      Version raw a l init rt first ∧ Version raw' b l' init' rt' second ∧
      Protocol d t code cap a l rt b l' rt' := by
  obtain ⟨t,a,b,checked,adminOK,exec,old,new,v,v',slots,slots',migration,_⟩ := cert
  refine ⟨t,a,b,v,v',BoundedABI.certify checked old new v v' slots slots',fun _ => initial old,?_,?_,?_⟩
  · exact fun _ _ h hit denied => Admin.denied adminOK h hit fun ok => denied ⟨ok.1,ok.2.1⟩
  · exact fun _ _ h active hit => Admin.denied adminOK h hit fun x =>
      Nat.one_ne_zero (active.2.1.symm.trans x.2.2)
  · intro j f h s hit sender amount
    exact exec.world migration slots'.stable new h ((initial old).mp s).2 hit ⟨sender,amount,s.2.1⟩

end BoundedMigration

namespace Migration
/-- Bind the exact implementation addresses, proxy image and the checked
    width table once for indexed and scalar histories, readers and funded calls. -/
structure Relay extends Proxy.Config where
  table : ProxyWidths.Table
  runtime : Bytes

instance : Coe Relay Proxy.Config := ⟨Relay.toConfig⟩

namespace Relay
abbrev model (d : Relay) := BoundedRelay.model d.table
end Relay
end Migration
end Hence.IR.Auto
