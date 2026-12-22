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

theorem Writes.protected {a l name cap s u}
    (writes : Writes cap name s u (decode l name u)) (sound : Sound a l name cap u)
    (k : Nat) (bound : slot (cap+1) 0 ≤ k) : u.current k = s.current k := by
  rcases writes with same | ⟨x,y,hx,hy,_,frame⟩
  · rw [same]
  apply Classical.byContradiction
  intro ne
  have idx := Nat.le_trans (sound.registry.bound y hy) sound.registry.size
  rcases frame k ne with conflict | ⟨_,_,conflict⟩ <;> simp only [slot,index,top,Addr] at * <;> omega

theorem protects {a l name cap code} (cert : Routed a l code (Post a l name cap code)) :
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
      exact writes.protected sound k bound
    · rcases outcomes failed gas with h|h <;> rw [h] <;> exact ih

/-- A successful direct deployment, followed by any finite number of
    entered calls, establishes all storage preconditions for migration. -/
def CreatedHistory (a : DSL.Contract) (l : Layout) (name : String) (cap limit : Nat)
    (init code : Bytes) : Prop :=
  ∀ {sender addr value gas access c s paid t}, sender < 2^160 →
    Deployment.run init sender addr value gas access = .created c s paid →
    Auto.History c s t → c = code ∧ Sound a l name cap t ∧
      t.current Proof.Account.Proxy.tag = 0 ∧ Spare cap limit t.current

/-- The application source, canonical layout and exact images used for
    this history are inputs to the combined migration statement. -/
def Package (raw : List Nat) (l : Layout) (name : String) (cap limit : Nat)
    (init code : Bytes) : Prop :=
  ∃ a, Version.decoded false raw = some ⟨a,[]⟩ ∧
    Verified raw a l name cap ⟨[],[],[]⟩ init code ∧ Protected a l name cap code ∧
    CreatedHistory a l name cap limit init code

theorem Verified.package {raw a l name cap init code limit}
    (v : Verified raw a l name cap ⟨[],[],[]⟩ init code) : Package raw l name cap limit init code := by
  refine ⟨a,v.source.decoded,v,protects v.runtime,?_⟩
  intro sender addr value gas access c s paid t caller ok calls
  rw [v.creation] at ok
  dsimp only [Genesis.receipt,Deployment.install,Deployment.reject] at ok
  split at ok
  · split at ok
    · contradiction
    split at ok
    · contradiction
    cases ok
    have prior := protects v.runtime (v.initializes _ _ _ caller).2 calls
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
    (admin : World.Address) (budget : Nat) : Prop :=
  ∀ {sender addr value gas access c s paid t}, sender < 2^160 →
    Deployment.run boot sender addr value gas access = .created c s paid →
    Auto.History c s t →
    ∀ (i : Input) (e : Storage.Env), EVM.read 4 i.data = Proof.Account.Proxy.selector →
    admin.val = e.caller → i.value = 0 → e.static = false →
    ∃ a b u, Version.decoded false raw = some ⟨a,[]⟩ ∧ Version.decoded false next = some ⟨b,[]⟩ ∧
      c = code ∧ Sound a l name old t ∧ t.current tag = 0 ∧
      Finished proxy i e t budget false [] u ∧ u.logs = t.logs ∧
      Unchanged t.current u.current ∧ decode r name u = decode l name t ∧
      ∀ z, Auto.History replacement u z → Sound b r name limit z ∧ z.current tag = 1

theorem Upgrade.transition {proxy admin first second budget l r p name old limit raw next
    boot code init replacement}
    (v : Upgrade proxy admin first second budget l r p name old limit false false raw next)
    (earlier : Package raw l name old limit boot code)
    (later : Package next r name limit limit init replacement) :
    Transition raw boot code next replacement l r name old limit proxy admin budget := by
  obtain ⟨d,a,b,rt,config,_,left,right,_,_,_,_,_,_,_,_,_,_,_,_,_,exec,_,retain⟩ := v
  obtain ⟨_,src,_,_,installed⟩ := earlier
  obtain ⟨_,dst,new,keep,_⟩ := later
  rw [left.1] at src
  rw [right.1] at dst
  cases src
  cases dst
  intro sender addr value gas access c s paid t caller created prior i e hit auth zero rw
  obtain ⟨same,ok,tag0,room⟩ := installed caller created prior
  have policy : d.admin = admin := congrArg Proof.Account.Proxy.Config.admin config
  have out := exec t ok.ordinary.1 (retain t ok room).1 i e hit ⟨policy ▸ auth,zero,tag0⟩
  rw [rw,ite_eq_right (by decide)] at out
  obtain ⟨u,finish,applied⟩ := out
  obtain ⟨tag1,logs,unchanged,eq,ready⟩ := (retain t ok room).2 u e applied
  refine ⟨a,b,_,left.1,right.1,same,ok,tag0,rt ▸ finish,logs,unchanged,eq,?_⟩
  intro z calls
  obtain ⟨sound,frame⟩ := keep ready calls
  have bound := new.bound.2
  exact ⟨sound,(frame _ (by unfold slot tag modulus capacity at *; omega)).trans tag1⟩

end Hence.IR.Auto.Relation
