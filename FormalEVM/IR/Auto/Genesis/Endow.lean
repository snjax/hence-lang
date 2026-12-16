import FormalEVM.Proof.Inventory.BootLiteral

/- Constructor writes to entity fields owned by the creator. Each pair is
   (bank tag, literal); the low 160 bits of a physical key select the owner.
   Keep modular arithmetic for the execution theorem even for invalid senders. -/
namespace FormalEVM.IR.Auto.Genesis.Endow
open EVM Proof.Inventory.Boot Region

abbrev Entries := List (Nat × Nat)

def base (tag : Nat) := (tag <<< 160) % modulus
def key (sender tag : Nat) := (sender + base tag) % modulus

theorem address {sender tag : Nat} (h : sender < 2^160)
    (fits : base tag + 2^160 ≤ modulus) : key sender tag = base tag + sender := by
  rw [key,Nat.add_comm,Nat.mod_eq_of_lt (by omega)]

def apply (sender : Nat) : Entries → Storage.State → Storage.State
  | [], s => s
  | (tag,n)::xs, s => apply sender xs (s.store {} (key sender tag) n)

def fee (sender : Nat) : Entries → Storage.State → Nat
  | [], _ => 0
  | (tag,n)::xs, s =>
    pushFee n + 14 + price s {} (key sender tag) n +
      fee sender xs (s.store {} (key sender tag) n)

def after : Entries → Nat → Nat
  | [], pc => pc
  | (_,n)::xs, pc => after xs (advance pc n + 8)

def writes (c : Bytes) : Entries → Nat → Bool
  | [], _ => true
  | (tag,n)::xs, pc =>
    decide (n ≠ 0) && literal c pc n &&
    sees c (advance pc n) [.lit 1 tag, .lit 1 160, .op 0x1b, .op 0x33, .op 0x01, .op 0x55] &&
    writes c xs (advance pc n + 8)

variable {sender pc : Nat} {xs : Entries} {s : Storage.State} {c : Bytes} {i : Input}

theorem untouched {k : Nat} (free : ∀ x ∈ xs, k ≠ key sender x.1) :
    (apply sender xs s).current k = s.current k := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at free
    rw [apply,ih free.2,Storage.State.store_other _ _ free.1]

theorem select {mem : Bytes} {tag n addr : Nat}
    (op : sees c pc [.lit 1 tag, .lit 1 160, .op 0x1b, .op 0x33, .op 0x01, .op 0x55] = true) :
    Storage.Plain c i {caller := sender,self := addr} ⟨pc,[n],mem⟩ s
      14 ⟨pc+7,[key sender tag,n],mem⟩ s ∧
    (c[pc+7]?.getD 0).toNat = 0x55 := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at op
  obtain ⟨⟨a,b⟩,⟨d,e⟩,sh,who,add,put,_⟩ := op
  refine ⟨?_,put⟩
  refine Storage.first (Storage.step_next (Proof.Steps.push1 a b)) (by simp) ?_
  refine Storage.first (Storage.step_next (Proof.Steps.push1 d e)) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨pc+5,[base tag,n],mem⟩) (t := s) ?_ (by simp) ?_
  · simp only [Storage.step,EVM.step,sh]; rfl
  refine Storage.first (g := 2) (b := ⟨pc+6,[sender,base tag,n],mem⟩) (t := s) ?_ (by simp) ?_
  · simp only [Storage.step,EVM.step,who]; rfl
  apply Storage.one
  · simp only [Storage.step,EVM.step,add]; rfl
  · simp

theorem path (sender addr : Nat) (ok : writes c xs pc = true) :
    ∃ need, Storage.Path c i {caller := sender, self := addr} ⟨pc,[],[]⟩ s
      (fee sender xs s) need ⟨after xs pc,[],[]⟩ (apply sender xs s) ∧
      need ≤ fee sender xs s + 2301 ∧ (apply sender xs s).refund = s.refund := by
  induction xs generalizing s pc with
  | nil => exact ⟨0,.refl _ _,Nat.zero_le _,rfl⟩
  | cons x xs ih =>
    obtain ⟨tag,n⟩ := x
    simp only [writes,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨pos,a⟩,b⟩,tail⟩ := ok
    have lit := push (i := i) (xs := []) a (by decide)
    obtain ⟨index,d⟩ := select (mem := []) (s := s) (i := i) (sender := sender) (addr := addr) (n := n) b
    have before := Storage.join (Storage.Path.ofPure lit) index
    have put := store (s := s) (i := i) (e := {caller := sender,self := addr})
      (xs := []) (mem := []) (k := key sender tag) (v := n) d rfl (by decide)
    change Storage.Path _ _ _ _ _ (price s {} (key sender tag) n)
      (max 2301 (price s {} (key sender tag) n)) _ (s.store {} (key sender tag) n) at put
    obtain ⟨_,rest,lim,back⟩ := ih (s := s.store {} (key sender tag) n) tail
    refine ⟨_, (before.trans put).trans rest, ?_, ?_⟩
    · simp only [fee]
      omega
    · rw [apply,back]
      simp [Storage.State.store,Storage.refundDelta,pos]

end FormalEVM.IR.Auto.Genesis.Endow
