import Hence.IR.Auto.Relation.Migration

/-! Storage histories for upgrades of indexed Auto implementations. An entered
    call runs the literal implementation. No installation, forwarding or
    DELEGATECALL equivalence is presumed by a history. -/
namespace Hence.IR.Auto.Relation
open EVM

/-- Preserve all high words including the version tag. This also applies
    after the version switch, when the tag is already nonzero. -/
def Protected (a : DSL.Contract) (l : Layout) (name : String) (cap : Nat) (rt : Bytes) : Prop :=
  ∀ {s t}, Sound a l name cap s → Auto.History rt s t →
    Sound a l name cap t ∧ ∀ k, slot (cap+1) 0 ≤ k → t.current k = s.current k

def ProtectsFrame (F : Storage.State → Storage.State → DSL.State → Prop)
    (a : DSL.Contract) (l : Layout) (name : String) (cap : Nat) : Prop :=
  ∀ {s u}, F s u (decode l name u) → Sound a l name cap u →
    ∀ k, slot (cap+1) 0 ≤ k → u.current k = s.current k

theorem Writes.protected {name cap s u b} (writes : Writes cap name s u b)
    (ids : ∀ y, Addr y → u.current (index y) ≤ cap)
    (k : Nat) (bound : slot (cap+1) 0 ≤ k) : u.current k = s.current k := by
  rcases writes with same | ⟨x,y,hx,hy,_,frame⟩
  · rw [same]
  apply Classical.byContradiction
  intro ne
  have idx := ids y hy
  rcases frame k ne with conflict | ⟨_,_,conflict⟩ <;> simp only [slot,index,top,Addr] at * <;> omega

theorem protectsPlain {a l name cap} : ProtectsFrame (Writes cap name) a l name cap :=
  fun h ok => h.protected (fun y hy => Nat.le_trans (ok.registry.bound y hy) ok.registry.size)

theorem protects {F a l name cap code} (frame : ProtectsFrame F a l name cap)
    (cert : Routed a l code (PostWith F a l name cap code)) :
    Protected a l name cap code := by
  intro s t ok calls
  induction calls with
  | nil => exact ⟨ok,fun _ _ => rfl⟩
  | next i e gas _ valid ih =>
    rcases cert i e _ valid ih.1.ordinary with bad | ⟨_,_,_,_,post⟩
    · rcases outcomes bad.2 gas with h|h <;> rw [h] <;> exact ih
    rcases post ih.1 with ⟨_,u,_,_,sound,settle,writes⟩ | ⟨_,_,_,_,_,_,_,failed⟩
    · rcases settled settle gas with h|h
      · rw [h]; exact ih
      rw [h]
      refine ⟨sound,fun k bound => Eq.trans ?_ (ih.2 k bound)⟩
      exact frame writes sound k bound
    · rcases outcomes failed gas with h|h <;> rw [h] <;> exact ih

/-- A successful direct deployment, followed by any finite number of
    entered calls, establishes all storage preconditions for migration. -/
def CreatedHistory (a : DSL.Contract) (l : Layout) (name : String) (cap limit : Nat)
    (init code : Bytes) (factory : Bool) : Prop :=
  ∀ {data sender addr value gas access c s paid t}, sender < 2^160 → (factory = false → data = []) →
    Deployment.run (init ++ data) sender addr value gas access = .created c s paid →
    Auto.History c s t → c = code ∧ Sound a l name cap t ∧
      t.current Proof.Account.Proxy.tag = 0 ∧ Spare cap limit t.current

/-- The application source, checked layout and exact images used for
    this history are inputs to the combined migration statement. -/
def PackageWith (factory : Bool) (witness : DSL.Contract → Prop)
    (raw : List Nat) (l : Layout) (name : String) (cap limit : Nat)
    (init code : Bytes) : Prop :=
  ∃ a, Version.decoded factory raw = some ⟨a,[]⟩ ∧ witness a ∧ Protected a l name cap code ∧
    CreatedHistory a l name cap limit init code factory

def Package (raw : List Nat) (l : Layout) (name : String) (cap limit : Nat)
    (init code : Bytes) : Prop :=
  PackageWith false (fun a => Verified raw a l name cap ⟨[],[],[]⟩ init code)
    raw l name cap limit init code

theorem Verified.package {raw a l name cap init code limit}
    (v : Verified raw a l name cap ⟨[],[],[]⟩ init code) : Package raw l name cap limit init code := by
  refine ⟨a,v.source.decoded,v,protects protectsPlain v.runtime,?_⟩
  intro data sender addr value gas access c s paid t caller empty ok calls
  rw [empty rfl,List.append_nil,v.creation] at ok
  dsimp only [Genesis.receipt,Deployment.install,Deployment.reject] at ok
  split at ok
  · split at ok
    · contradiction
    split at ok
    · contradiction
    cases ok
    have prior := protects protectsPlain v.runtime (v.initializes _ _ _ caller).2 calls
    have bound := v.bound.2
    refine ⟨rfl,prior.1,prior.2 _ ?_,fun _ _ _ _ _ => prior.2 _ (by unfold slot; omega)⟩
    unfold slot Proof.Account.Proxy.tag modulus capacity at *
    omega
  · split at ok <;> first | contradiction | split at ok <;> contradiction

open Proof.Account.Proxy (tag)

/-- The same state threads both histories and the authorized switch.
    Finished includes out-of-gas rollback and success at the stated bound.
    Only the earlier constructor runs. -/
def Transition (raw : List Nat) (boot code : Bytes) (next : List Nat) (replacement : Bytes)
    (l r : Layout) (name : String) (old limit : Nat) (proxy : Bytes)
    (admin : World.Address) (budget : Nat) (factoryA : Bool := false) (factoryB : Bool := false) : Prop :=
  ∀ {data sender addr value gas access c s paid t}, sender < 2^160 → (factoryA = false → data = []) →
    Deployment.run (boot ++ data) sender addr value gas access = .created c s paid →
    Auto.History c s t →
    ∀ (i : Input) (e : Storage.Env), EVM.read 4 i.data = Proof.Account.Proxy.selector →
    admin.val = e.caller → i.value = 0 → e.static = false →
    ∃ a b u, Version.decoded factoryA raw = some ⟨a,[]⟩ ∧ Version.decoded factoryB next = some ⟨b,[]⟩ ∧
      c = code ∧ Sound a l name old t ∧ t.current tag = 0 ∧
      Finished proxy i e t budget false [] u ∧ u.logs = t.logs ∧
      Unchanged t.current u.current ∧ decode r name u = decode l name t ∧
      ∀ z, Auto.History replacement u z → Sound b r name limit z ∧ z.current tag = 1

theorem Upgrade.transition {proxy admin first second budget l r p name old limit raw next
    boot code init replacement factoryA factoryB witnessA witnessB bounds mapA mapB}
    (v : Upgrade proxy admin first second budget l r p name old limit factoryA factoryB raw next bounds mapA mapB)
    (earlier : PackageWith factoryA witnessA raw l name old limit boot code)
    (later : PackageWith factoryB witnessB next r name limit limit init replacement) :
    Transition raw boot code next replacement l r name old limit proxy admin budget factoryA factoryB := by
  obtain ⟨d,a,b,rt,config,_,left,right,_,_,_,_,_,_,_,_,limits,_,_,_,_,exec,_,retain⟩ := v
  obtain ⟨_,src,_,_,installed⟩ := earlier
  obtain ⟨_,dst,_,keep,_⟩ := later
  rw [left.1] at src
  rw [right.1] at dst
  cases src
  cases dst
  intro data sender addr value gas access c s paid t caller suffix created prior i e hit auth zero rw
  obtain ⟨same,ok,tag0,room⟩ := installed caller suffix created prior
  have policy : d.admin = admin := congrArg Proof.Account.Proxy.Config.admin config
  have out := exec t ok.ordinary.1 (retain t ok room).1 i e hit ⟨policy ▸ auth,zero,tag0⟩
  rw [rw,ite_eq_right (by decide)] at out
  obtain ⟨u,finish,applied⟩ := out
  obtain ⟨tag1,logs,unchanged,eq,ready⟩ := (retain t ok room).2 u e applied
  refine ⟨a,b,_,left.1,right.1,same,ok,tag0,rt ▸ finish,logs,unchanged,eq,?_⟩
  intro z calls
  obtain ⟨sound,frame⟩ := keep ready calls
  have bound := limits.2.2
  exact ⟨sound,(frame _ (by unfold slot tag modulus capacity at *; omega)).trans tag1⟩

end Hence.IR.Auto.Relation
