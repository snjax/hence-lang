import FormalEVM.IR.ServiceBucket
import FormalEVM.IR.StaticABI

namespace FormalEVM.IR.ServiceRoute
open EVM DSL.Service

def endpoint (d : DSL.Method) : Endpoint := ⟨d.name,d.canonical,d.inputs⟩

variable {p : Program} {i : Input} {d : DSL.Method} {xs : List Nat}

theorem inherited (member : d ∈ p.base.contract.methods) : endpoint d ∈ p.endpoints :=
  List.mem_append_left _ (List.mem_map_of_mem (f := endpoint) member)

/-- The byte decoder and the independent indexed ABI reads agree on the
    exact output list, even with surplus bytes after the arguments. -/
theorem args_iff (long : 4 ≤ i.data.length) :
    decode d.inputs ((i.data.drop 4).map UInt8.toNat) = some xs ↔
      StaticABI.size d ≤ i.data.length ∧
      d.toSignature.accepts (StaticABI.args d i) = true ∧ xs = StaticABI.args d i := by
  have len : (StaticABI.args d i).length = d.inputs.length := values_length _ _ _
  rw [decode_iff long,DSL.Signature.accepts,len,beq_self_eq_true,Bool.true_and]
  rfl

/-- Service routing classifies calldata. StaticABI additionally checks the
    zero-value restriction of inherited nonpayable methods. -/
theorem decodes_iff (valid : p.valid = true) (tags : (p.endpoints.map tag).Nodup)
    (member : endpoint d ∈ p.endpoints) :
    (i.value = 0 ∧ route p i = (.named d.name,xs)) ↔
      StaticABI.Decodes d i ∧ xs = StaticABI.args d i := by
  change (i.value = 0 ∧ route p i = (.named (endpoint d).name,xs)) ↔ _
  rw [named_iff valid tags member]
  constructor
  · rintro ⟨zero,long,hit,decoded⟩
    obtain ⟨size,typed,eq⟩ := (args_iff (d := d) long).mp decoded
    exact ⟨⟨hit,⟨zero,size⟩,typed⟩,eq⟩
  · rintro ⟨⟨hit,⟨zero,size⟩,typed⟩,eq⟩
    have long : 4 ≤ i.data.length := Nat.le_trans (Nat.le_add_right _ _) size
    exact ⟨zero,long,hit,(args_iff (d := d) long).mpr ⟨size,typed,eq⟩⟩

theorem decodes (valid : p.valid = true) (tags : (p.endpoints.map tag).Nodup)
    (member : endpoint d ∈ p.endpoints) :
    StaticABI.Decodes d i ↔
      i.value = 0 ∧ route p i = (.named d.name,StaticABI.args d i) := by
  rw [decodes_iff valid tags member]
  simp

variable {α : Type} {c : Bytes} {r : StaticABI.Table α c} {m : α}

/-- Linking by declarations suffices. The table checks the concrete selector
    of each row, so a proposer cannot silently swap two ABI bindings. -/
theorem covers (methods : p.endpoints.Perm (r.rows.map fun row => endpoint (r.method row))) :
    Covers p r.plan := by
  unfold Covers
  rw [r.contents,List.map_map]
  have perm := methods.map tag
  rw [List.map_map] at perm
  simpa only [Function.comp_def,show ∀ x, tag (endpoint (r.method x)) = (r.entry x).tag from
    r.selectors] using perm

/-- A decoded call to a matched nonpayable arm reaches the verified entry
    point. The supplied selectors may cover a strict subset of the program
    if the remaining selectors are checked separately for collisions. -/
theorem start (valid : p.valid = true) (tags : (p.endpoints.map tag).Nodup)
    (member : endpoint (r.method m) ∈ p.endpoints)
    (zero : i.value = 0) (named : route p i = (.named (r.method m).name,xs))
    (e : Storage.Env) (s : Storage.State) :
    xs = StaticABI.args (r.method m) i ∧ Reached c i e s 235 ⟨r.pc m,[],[]⟩ s := by
  obtain ⟨ok,args⟩ := (decodes_iff valid tags member).mp ⟨zero,named⟩
  exact ⟨args,r.start ok e s⟩

/-- For a closed table, all other outcomes terminate in rejection once
    each type-specific guard is shown to reject ill-typed arguments. -/
theorem refused (valid : p.valid = true) (link : Covers p r.plan)
    (members : ∀ m, endpoint (r.method m) ∈ p.endpoints)
    (bad : i.value ≠ 0 ∨ ∀ name args, route p i ≠ (.named name,args))
    (e : Storage.Env) (s : Storage.State)
    (types : ∀ m, (r.method m).toSignature.accepts (StaticABI.args (r.method m) i) ≠ true →
      Reached c i e s 235 ⟨r.pc m,[],[]⟩ s → Finished c i e s 300 true [] s) :
    Finished c i e s 300 true [] s := by
  refine r.malformed ?_ e s types
  intro row hit
  have correct := (decodes valid (link.distinct r.checked) (members row)).mp hit
  exact bad.elim (fun nz => nz correct.1) (fun miss => miss _ _ correct.2)

end FormalEVM.IR.ServiceRoute
