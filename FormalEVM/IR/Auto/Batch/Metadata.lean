import FormalEVM.IR.Auto.Batch.LedgerCatalog

/-! Populate the local history catalogue from a provider's dispatch
handoff, storage representation and generated basic blocks. Terminal
instructions and byte layouts are checked against the actual runtime. -/
namespace FormalEVM.IR.Auto.Batch.Leaf.Ledger
open EVM World.Execution

theorem fullReturn {c : Bytes} {i : Input} {e : Storage.Env} {st t : Storage.State}
    {cap pc size : Nat} {tail : List Nat} {m : Bytes}
    (path : ReachedFrom {} c i e st cap ⟨pc,0::size::tail,m⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0xf3)
    (len : size = m.length) (room : cap ≤ LP.reserve) :
    Finished c i e st LP.reserve false m t := by
  apply path.halt _ room
  apply Storage.step_halt
  simp [EVM.step,op,len,slice,expand]

theorem stop {c : Bytes} {i : Input} {e : Storage.Env} {st t : Storage.State}
    {cap pc : Nat} {xs : List Nat} {m : Bytes}
    (path : ReachedFrom {} c i e st cap ⟨pc,xs,m⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0)
    (room : cap ≤ LP.reserve) :
    Finished c i e st LP.reserve false [] t := by
  exact path.halt (Storage.step_halt (by simp [EVM.step,op])) room

theorem byteMask (x : Nat) : 255 &&& x = x % 256 := by
  rw [Nat.and_comm]
  exact Nat.and_two_pow_sub_one_eq_mod x 8

theorem unpackLow {a b c w : Nat} (eq : w = ((c <<< 16) ||| (b <<< 8)) ||| a)
    (lo : a < 256) : 255 &&& w = a := by
  rw [eq]
  simp only [Nat.and_or_distrib_left,byteMask,Nat.shiftLeft_eq,
    show 2^8 = (256 : Nat) by decide,show 2^16 = (65536 : Nat) by decide]
  simp [show c * 65536 % 256 = 0 by omega,Nat.mod_eq_of_lt lo]

/-- Any disjoint triple of unsigned bytes, read with SHR and AND. -/
theorem unpack {a b c w : Nat} (eq : w = ((c <<< 16) ||| (b <<< 8)) ||| a)
    (lo : a < 256) (mid : b < 256) (hi : c < 256) :
    255 &&& w = a ∧ 255 &&& (w >>> 8) = b ∧ 255 &&& (w >>> 16) = c := by
  subst w
  simp only [Nat.shiftRight_or_distrib,Nat.and_or_distrib_left,byteMask]
  simp only [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  simp only [show 2^8 = (256 : Nat) by decide,show 2^16 = (65536 : Nat) by decide]
  all_goals
    simp [show c * 65536 % 256 = 0 by omega, show b * 256 % 256 = 0 by omega,
      show c * 65536 / 256 % 256 = 0 by omega, show b * 256 / 65536 = 0 by omega,
      Nat.div_eq_of_lt lo,show a / 65536 = 0 by omega,
      Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt mid,Nat.mod_eq_of_lt hi]

def bindStored {α : Type} [Published α] (src : α) {p : Profile Unit} {permit : Filter} (h : DSL.Fixed.Header)
    (checked : p.Checked permit h)
    (declared : (p.spec.method h.name).bind (fun x => header? x.toSignature) = some h)
    (_wire : Published.lookup src h.name = some h) : Binding p permit :=
  ⟨h,checked,declared⟩

/-- Reuse an existing signature for a no-argument view. A word can
either be stored directly or be read out of a packed header. -/
macro "stored_view " ns:ident dsl:ident m:ident " using " "[" mods:ident,* "]" : term => do
  let proj (id : Lean.Ident) (n : Lean.Name) := Lean.mkIdentFrom id (id.getId ++ n)
  let src := proj dsl `program
  let method := proj ns `method
  let key := proj ns (`Method ++ m.getId)
  let view := proj dsl (`View ++ m.getId)
  let valid := proj dsl `Valid
  let rep := proj ns `Represents
  let admit := proj dsl `view_iff
  let getter := proj dsl `View.Valid
  let args := proj dsl `View.args
  let val := proj dsl `View.value
  let entry := proj ns `enter
  let price := proj ns `price
  let fragment := proj ns `fragment
  `((bindStored $src (header ($method $key)) (by
      intro j f _ native image i zero size tag _ _ s pre
      change $valid s ∧ $rep _ (project j f.owner) s at pre
      have h := ReachedFrom.start ($entry (m := $key) (i := i) ⟨zero,size,tag⟩
        (context j f) (project j f.owner)) (by decide +kernel : $price $key ≤ 512)
      stitch_storage h using [$mods,*] until [LP.Shared.reply $fragment]
      have done := LP.reply $fragment h (.inl rfl) (by decide)
      have v := pre.1
      have info := pre.2.info
      first
      | rw [info.owner] at done
      | have digits := v.digits
        erw [unpackLow info.header (by omega)] at done
      have bill := localReceipt native image done
      refine ⟨(⟨.success ($val s $view),[]⟩,s),?_,.success (($view).fits v) ?_ ?_ bill⟩
      · exact ($admit (v := $view) v f.sender.isLt (by simp [$getter:ident,$args:ident])).mpr
          ⟨rfl,rfl⟩
      · exact ⟨v,pre.2.same rfl⟩
      · exact LP.Emitted.none) (by rfl) (by rfl)))

macro "issuer_change " ns:ident dsl:ident m:ident " using " "[" mods:ident,* "]" : term => do
  let proj (id : Lean.Ident) (n : Lean.Name) := Lean.mkIdentFrom id (id.getId ++ n)
  let key := proj ns (`Method ++ m.getId)
  let src := proj dsl `program
  let valid := proj dsl `Valid
  let rep := proj ns `Represents
  let admit := proj dsl (.str .anonymous (m.getId.getString! ++ "_iff"))
  let assign := proj dsl `assignResult
  let entry := proj ns `enter
  let price := proj ns `price
  let fragment := proj ns `fragment
  let name := Lean.Syntax.mkStrLit m.getId.getString!
  `((Special.mk ⟨$name, [.scalar .address],[],false⟩ (.unit $src) ⟨rfl,rfl⟩ (by
      intro j f native image i zero size tag clean _ s pre
      change $valid s ∧ $rep _ (project j f.owner) s at pre
      let a := read 32 (i.data.drop 4)
      change DSL.Fixed.accepts [.address] [a] = true at clean
      simp only [DSL.Fixed.accepts,DSL.Fixed.Atom.accepts,Bool.and_eq_true,
        decide_eq_true_eq,and_true] at clean
      have word : read 32 (i.data.drop 4) >>> 160 = 0 :=
        (Nat.shiftRight_eq_div_pow _ _).trans (Nat.div_eq_of_lt clean)
      refine ⟨$assign s f.sender.val a f.readOnly,(fun _ => []),
        ⟨rfl,($admit pre.1 f.sender.isLt clean).mpr (Prod.eta _)⟩,?_⟩
      have h := ReachedFrom.start ($entry (m := $key) (i := i) ⟨zero,size,tag⟩
        (context j f) (project j f.owner)) (by decide +kernel : $price $key ≤ 512)
      stitch_storage h using [$mods,*] returning [LP.Shared.reject $fragment]
      all_goals
        first | exact False.elim ((by assumption : ¬read 32 (i.data.drop 4) >>> 160 = 0) word) | skip
      all_goals
        simp only [Proof.xor_zero,pre.2.info.owner,context] at *
        unfold $assign:ident
        first
        | rw [ite_eq_left (by assumption)]
          exact .failure (localReceipt native image
            (h.abort (LP.Shared.rejectValid $fragment) (by simp) (by exact of_decide_eq_true rfl)))
        | rw [ite_eq_right (by exact not_not_intro (by assumption))]
          first
          | rw [ite_eq_left (by assumption)]
            exact .staticViolation (by assumption) (localException native image (h _))
          | rw [ite_eq_right (by simp [show f.readOnly = false by assumption])]
            have done := stop h (by decide +kernel) (by decide)
            exact .success (by decide) ⟨pre.1.appoint clean,pre.2.appoint (context j f) a⟩
              LP.Emitted.none (localReceipt native image done))))

/-- Storage-independent normalization of the DSL's string fields. The
last word is needed only when a reader can actually observe it. -/
theorem boundedWords {field : DSL.Bounded.Field} {s : DSL.State} {bs : Bytes}
    (ok : field.holds s bs) :
    bs.length ≤ field.capacity ∧ s (.scalar field.name) = bs.length ∧
    s (.scalar (field.name ++ "$0")) = DSL.Bounded.number 32 bs ∧
    (32 < bs.length → s (.scalar (field.name ++ "$1")) =
        DSL.Bounded.number 32 (bs.drop 32)) := by
  obtain ⟨len,words⟩ := ok
  by_cases short : field.capacity ≤ 32
  · simp [DSL.Bounded.Field.keys,DSL.Bounded.Field.words,short] at words
    exact ⟨len,words.1,words.2,by omega⟩
  · simp [DSL.Bounded.Field.keys,DSL.Bounded.Field.words,short] at words
    exact ⟨len,words.1,words.2.1,fun _ => words.2.2⟩

theorem encodeText {c : Bytes} {i : Input} {e : Storage.Env} {st t : Storage.State}
    {bs m : Bytes} (h : Finished c i e st LP.reserve false m t) (eq : stringBytes bs = m) :
    Finished c i e st LP.reserve false (stringBytes bs) t := eq.symm ▸ h

macro "bounded_view " ns:ident dsl:ident m:ident " packed " "[" left:ident "," right:ident "]"
    " using " "[" mods:ident,* "]" : term => do
  let proj (id : Lean.Ident) (n : Lean.Name) := Lean.mkIdentFrom id (id.getId ++ n)
  let key := proj ns (`Method ++ m.getId)
  let src := proj dsl `program
  let valid := proj dsl `Valid
  let rep := proj ns `Represents
  let admit := proj dsl (.str .anonymous (m.getId.getString! ++ "_iff"))
  let entry := proj ns `enter
  let price := proj ns `price
  let name := Lean.Syntax.mkStrLit m.getId.getString!
  unless left.getId != right.getId && (m.getId == left.getId || m.getId == right.getId) do
    Lean.Macro.throwErrorAt m "expected one of two distinct packed fields"
  let lh := proj dsl (`Valid ++ left.getId)
  let rh := proj dsl (`Valid ++ right.getId)
  let held ← if m.getId == left.getId then `(long) else `(short)
  let bs ← if m.getId == left.getId then `(x) else `(y)
  let done ← if m.getId == left.getId then `(tactic| (
      erw [title] at *
      try simp only [Proof.flag_zero] at *
      try erw [letters] at result
      try erw [extra (by omega)] at result))
    else `(tactic| (erw [ticker] at *; try erw [mark] at result))
  `((Special.mk ⟨$name,[],[],true⟩ (.text $src) ⟨rfl,rfl,rfl⟩ (by
      intro j f native image i zero size tag _ _ s pre
      change $valid s ∧ $rep _ (project j f.owner) s at pre
      obtain ⟨x,long⟩ := $lh pre.1
      obtain ⟨y,short⟩ := $rh pre.1
      obtain ⟨lx,nx,ax,bx⟩ := boundedWords long
      obtain ⟨ly,ny,ay,_⟩ := boundedWords short
      have lenx : x.length ≤ 64 := lx
      have leny : y.length ≤ 32 := ly
      have info := pre.2.info
      have digits := pre.1.digits
      have packed := info.header
      erw [nx,ny] at packed
      have lengths := unpack packed (by omega) (by omega) (by omega)
      have title := lengths.2.1
      have ticker := lengths.2.2
      have letters := info.name.trans ax
      have mark := info.symbol.trans ay
      have extra := info.extra
      erw [nx] at extra
      have extra := fun a => (extra a).trans (bx a)
      refine ⟨(⟨.success 0,[]⟩,s),fun _ => stringBytes $bs,
        ⟨$bs,($admit $held).mpr ⟨rfl,rfl⟩,by omega,rfl,rfl⟩,?_⟩
      have h := ReachedFrom.start ($entry (m := $key) (i := i) ⟨zero,size,tag⟩
        (context j f) (project j f.owner)) (by decide +kernel : $price $key ≤ 512)
      stitch_storage h using [$mods,*] returning []
      all_goals
        try (exfalso; omega)
      all_goals
        have result := fullReturn h (by decide +kernel) (by simp) (by decide)
        try simp only [Allowance.touched] at result
        $done:tactic
        have done := encodeText (bs := $bs) result (by
          unfold stringBytes
          repeat' first | rfl | omega | split)
        have bill := localReceipt native image done
        refine .success (by decide) ?_ ?_ bill
        · exact ⟨pre.1,pre.2.same rfl⟩
        · exact LP.Emitted.none)))

end FormalEVM.IR.Auto.Batch.Leaf.Ledger
