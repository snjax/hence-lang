import FormalEVM.IR.Auto.Batch.Store

/-! Optional constructor write to the sender's address-table cell. The
source, base and opcodes must all lie in the fixed part of the initcode. -/
namespace FormalEVM.IR.Auto.Batch.InitialCredit
open EVM Region Proof.Inventory.Boot

abbrev Plan := Option (Nat × Source)

def checked (c : Bytes) (offset arity : Nat) (plan : Plan) (pc : Nat) : Bool :=
  match plan with
  | none => true
  | some (base,src) =>
    let atBase := src.endPC pc
    let atCaller := advance atBase base
    decide (base ≤ 2^160) && src.checked c pc offset arity &&
      checkedLiteral c atBase base && Source.caller.checked c atCaller offset arity &&
      site c (atCaller+1) [.op 0x01,.op 0x55]

def after (plan : Plan) (pc : Nat) : Nat :=
  match plan with
  | none => pc
  | some (base,src) => advance (src.endPC pc) base + 3

def apply (sender : Nat) (args : List Nat) (plan : Plan) (s : Storage.State) : Storage.State :=
  match plan with
  | none => s
  | some (base,src) => s.store {} (base + sender) (src.value sender args)

def paid (sender : Nat) (args : List Nat) (plan : Plan) (s : Storage.State) : Nat :=
  match plan with
  | none => 0
  | some (base,src) =>
    src.fee + pushFee base + 2 + 3 + price s {} (base + sender) (src.value sender args)

theorem save {c rt data : Bytes} {pc n : Nat} {s : Storage.State} {i : Input}
    {plan : Plan} (sender addr : Nat) (ok : checked c rt.length n plan pc = true)
    (full : data.length = 32*n) (bound : sender < 2^160) (suffix : Bytes := data) :
    let args := decode n data
    ∃ need, Storage.Path (c ++ suffix) i {caller := sender,self := addr}
      ⟨pc,[],rt ++ data⟩ s (paid sender args plan s) need
      ⟨after plan pc,[],rt ++ data⟩ (apply sender args plan s) ∧
      need ≤ paid sender args plan s + 2301 := by
  rcases plan with _ | ⟨base,src⟩
  · exact ⟨0,.refl _ _,Nat.zero_le _⟩
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨limit,value⟩,literal⟩,caller⟩,ops⟩ := ok
  let x := src.value sender (decode n data)
  have push := Source.push (sender := sender) (addr := addr) (s := s) (i := i) value full suffix
  have key := pushMemory (i := i) (m := rt ++ data) (xs := [x])
    (checkedLiteral.append literal suffix) (by simp)
  have both := Storage.join push (Storage.Path.ofPure key)
  have load := Storage.join both (Source.pushOn _ (by simp) caller full suffix)
  have tail := site.append ops suffix
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at tail
  obtain ⟨add,op,_⟩ := tail
  let atAdd := advance (src.endPC pc) base + 1
  have sum : Storage.Plain (c ++ suffix) i {caller := sender,self := addr}
      ⟨atAdd,[sender,base,x],rt ++ data⟩ s 3
      ⟨atAdd+1,[base+sender,x],rt ++ data⟩ s := by
    have fits : base + sender < modulus := by unfold modulus; omega
    apply Storage.one
    · simp only [Storage.step,EVM.step,atAdd,add,Nat.mod_eq_of_lt fits,Nat.add_comm sender base]
    · simp
  have put := store (s := s) (i := i) (e := {caller := sender,self := addr})
    (xs := []) (mem := rt ++ data) (k := base+sender) (v := x) op rfl (by decide)
  change Storage.Path _ _ _ _ _ (price s {} (base+sender) x) (max 2301 (price s {} (base+sender) x))
    _ (s.store {} (base+sender) x) at put
  refine ⟨_,(Storage.join load sum).trans put,?_⟩
  simp only [paid,Source.fee,x]
  omega

-- No extra opcodes without a credit. With a credit, the guard checks the
-- exact instruction order, argument offset and upper bound on the base.
#guard checked [] 0 0 none 0 && after none 9 == 9 && paid 2 [] none {} == 0
#guard checked [0x60,7,0x5f,0x33,0x01,0x55] 0 0 (some (0,.lit 7)) 0
#guard paid 2 [] (some (0,.lit 7)) {} == 22110
#guard checked [0x5b,0x61,0,42,0x51,0x60,3,0x33,0x01,0x55] 10 2 (some (3,.arg 1)) 1
#guard after (some (3,.arg 1)) 1 == 10 && (apply 2 [6,7] (some (3,.arg 1)) {}).current 5 == 7
#guard !(checked [0x60,7,0x5f,0x01,0x33,0x55] 0 0 (some (0,.lit 7)) 0)
#guard checked ([0x33,0x74] ++ write 21 (2^160) ++ [0x33,0x01,0x55]) 0 0
  (some (2^160,.caller)) 0
#guard !(checked ([0x33,0x74] ++ write 21 (2^160+1) ++ [0x33,0x01,0x55]) 0 0
  (some (2^160+1,.caller)) 0)

end FormalEVM.IR.Auto.Batch.InitialCredit
