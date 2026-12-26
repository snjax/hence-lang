import Hence.Core.Storage.Represent

/-! Two unrelated layouts. Both consumers spend one `decide` on the layout. -/
namespace Hence.Core.Storage.Examples
open EVM (Bytes Hash modulus write)

/-- A supply, a balance bank and a two-key allowance in plain words. -/
def token : Layout where
  entries := [.scalar [0],.direct [2^160] 160,.hashed 0 [32,32] 1]

/-- Two scalars, a two-field record per address and a hashed three-key
    record with four fields. The tag shares a word with the first address. -/
def orders : Layout where
  entries := [.scalar [0,1],.direct [2^162,2*2^162] 160,.hashed 7 [20,32,4] 4]
  tagBytes := 12
  fieldBits := 2

theorem token_ok : token.WellFormed := by decide
theorem orders_ok : orders.WellFormed := by decide

/-- The address bank may start at zero with the scalars above it, and a
    hashed family may use tag zero. -/
example : Layout.WellFormed
    {entries := [.direct [0] 160,.scalar [2^160,2^160+1],.hashed 0 [32,32] 1]} := by decide

/- Overlapping banks, a bank in the hashed region, a repeated tag and a
   record wider than `fieldBits` are all rejected. -/
example : ¬ Layout.WellFormed {entries := [.scalar [2^160],.direct [2^160] 160]} := by decide
example : ¬ Layout.WellFormed {entries := [.direct [2^161] 160]} := by decide
example : ¬ Layout.WellFormed {entries := [.direct [0] 160,.scalar [0]]} := by decide
example : ¬ Layout.WellFormed {entries := [.hashed 1 [32] 1,.hashed 1 [32,32] 1]} := by decide
example : ¬ Layout.WellFormed {entries := [.hashed 1 [32] 2]} := by decide

/-- The storage of a token as Solidity lays it out: the owner and the supply, balances, allowances, a record of two words for
    each address, and a list of records with two words. -/
def solidity : Layout where
  entries := [.scalar [0,1],.chain ⟨2,[]⟩ [(some 32,{})],.chain ⟨3,[]⟩ [(some 32,{}),(some 32,{})],
    .chain ⟨4,[]⟩ [(some 32,{})],.chain ⟨4,[]⟩ [(some 32,⟨1,[]⟩)],
    .scalar [5],.chain ⟨5,[]⟩ [(none,⟨0,[⟨2^64,2,0⟩]⟩)],.chain ⟨5,[]⟩ [(none,⟨0,[⟨2^64,2,1⟩]⟩)]]

/-- The mappings of the same token in Vyper. -/
def vyper : Layout where
  entries := [.scalar [0,1],.chain ⟨2,[]⟩ [(some 32,{})],.chain ⟨3,[]⟩ [(some 32,{}),(some 32,{})]]
  slotFirst := true

example : solidity.WellFormed := by decide
example : vyper.WellFormed := by decide

/- Two tables in one place, a mapping whose record runs into the next field, an element that is the field of another table,
   overlapping fixed arrays, and both schemes in one layout are all rejected. -/
example : ¬ Layout.WellFormed {entries := [.chain ⟨2,[]⟩ [(some 32,{})],.chain ⟨2,[]⟩ [(some 32,{})]]} := by decide
example : ¬ Layout.WellFormed {entries := [.chain ⟨4,[]⟩ [(some 32,⟨0,[⟨3,1,0⟩]⟩)],.chain ⟨4,[]⟩ [(some 32,⟨2,[]⟩)]]} := by decide
example : ¬ Layout.WellFormed {entries := [.chain ⟨5,[]⟩ [(none,⟨0,[⟨2^64,1,0⟩]⟩)],.chain ⟨5,[]⟩ [(none,⟨7,[]⟩)]]} := by decide
example : ¬ Layout.WellFormed {entries := [.chain ⟨0,[⟨3,1,0⟩]⟩ [],.chain ⟨2,[]⟩ []]} := by decide
example : ¬ Layout.WellFormed {entries := [.hashed 0 [32] 1,.chain ⟨4,[]⟩ [(some 32,{})]]} := by decide

/-- A number at the slot of an entry that somebody knows. If this passed, its owner could bring about a history in which a
    hash meets a fixed slot, by a call about his own entry. -/
example : ¬ Layout.WellFormed {entries := [.chain ⟨1,[]⟩ [(some 32,{})],
    .scalar [0x5fa5b2f4e3b1d1b2c8a4c1c4f0d3a2b1908f7e6d5c4b3a291807f6e5d4c3b2a1]]} := by decide

def allowance (owner spender : Nat) : Cell := ⟨2,[owner,spender],0⟩
def order (maker nonce side field : Nat) : Cell := ⟨2,[maker,nonce,side],field⟩

theorem allowance_valid {a b : Nat} (ha : a < modulus) (hb : b < modulus) :
    token.Valid (allowance a b) := ⟨_,rfl,⟨ha,hb,trivial⟩,Nat.one_pos⟩

theorem order_valid {m n s i : Nat} (hm : m < 2^160) (hn : n < modulus) (hs : s < 2^32)
    (hi : i < 4) : orders.Valid (order m n s i) := ⟨_,rfl,⟨hm,hn,hs,trivial⟩,hi⟩

variable [H : Hash] {asked : List Bytes} {physical : Nat → Nat} {state : Cell → Nat}

/-- The slot is literally what the bytecode computes. -/
theorem allowance_slot (a b : Nat) :
    token.slot (allowance a b) = 2^161 ||| H.word (write 32 0 ++ write 32 a ++ write 32 b) := by
  simp [Layout.slot,allowance,token,encode,hashedSlot]

theorem order_slot (m n s i : Nat) : orders.slot (order m n s i) =
    (2^161 ||| H.word (write 12 7 ++ write 20 m ++ write 32 n ++ write 4 s)) ^^^ i := by
  simp [Layout.slot,order,orders,encode,hashedSlot]

theorem approve (safe : ¬ Collides H token.risk asked) (rep : Represents token asked physical state)
    {a b : Nat} (ha : a < modulus) (hb : b < modulus)
    (hash : write 32 0 ++ write 32 a ++ write 32 b ∈ asked) (v : Nat) :
    Represents token asked
      (fun x => if x = 2^161 ||| H.word (write 32 0 ++ write 32 a ++ write 32 b) then v else physical x)
      (update state (allowance a b) v) := by
  rw [←allowance_slot]
  exact rep.write token_ok safe (allowance_valid ha hb)
    (fun p hp => List.mem_append_right _ (by simp [Layout.preimages,allowance,token,encode] at hp; simpa [hp] using hash)) v

theorem fill (safe : ¬ Collides H orders.risk asked) (rep : Represents orders asked physical state)
    {m n s i : Nat} (hm : m < 2^160) (hn : n < modulus) (hs : s < 2^32) (hi : i < 4)
    (hash : write 12 7 ++ write 20 m ++ write 32 n ++ write 4 s ∈ asked) (v : Nat) :
    Represents orders asked
      (fun x => if x = (2^161 ||| H.word (write 12 7 ++ write 20 m ++ write 32 n ++ write 4 s)) ^^^ i
        then v else physical x)
      (update state (order m n s i) v) := by
  rw [←order_slot]
  exact rep.write orders_ok safe (order_valid hm hn hs hi)
    (fun p hp => List.mem_append_right _ (by simp [Layout.preimages,order,orders,encode] at hp; simpa [hp] using hash)) v

end Hence.Core.Storage.Examples
