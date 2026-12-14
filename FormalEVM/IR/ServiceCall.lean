import FormalEVM.IR.ServiceRoute
import FormalEVM.DSL.Service.Isolation
import FormalEVM.World.Wire

namespace FormalEVM.IR.ServiceRoute
open EVM DSL.Service

private theorem read_head (n : Nat) (x : Nat) (tail : Bytes) (fits : x < 256^n) :
    EVM.read n (write n x ++ tail) = x := by
  have first (front : Bytes) :
      EVM.read front.length (front ++ tail) = EVM.read front.length front := by
    induction front with
    | nil => rfl
    | cons _ _ ih => simp [EVM.read,ih]
  have h := first (write n x)
  rw [write_length,read_write] at h
  exact h.trans (Nat.mod_eq_of_lt fits)

/-- The common wire encoder is a right inverse of the strict service decoder. -/
theorem arguments {ts : List DSL.Ty} {args : List Nat} {bs : Bytes}
    (encoded : FormalEVM.World.Wire.arguments ts args = some bs) :
    decode ts (bs.map UInt8.toNat) = some args := by
  induction ts generalizing args bs with
  | nil => cases args <;> simp [FormalEVM.World.Wire.arguments] at encoded; rfl
  | cons t ts ih =>
    cases args with
    | nil => contradiction
    | cons a args =>
      cases h : FormalEVM.World.Wire.arguments ts args with
      | none => simp [FormalEVM.World.Wire.arguments,h] at encoded
      | some tail =>
        simp [FormalEVM.World.Wire.arguments,h,FormalEVM.World.Wire.pack] at encoded
        obtain ⟨⟨_,fit⟩,rfl⟩ := encoded
        have bound : a < 256^32 := by
          cases t <;> simp [DSL.Ty.fits] at fit <;> omega
        have long : 32 ≤ (write 32 a ++ tail).length := by simp
        have len : (((write 32 a ++ tail).map UInt8.toNat).take 32).length = 32 := by
          rw [List.length_take,List.length_map,Nat.min_eq_left long]
        rw [decode,len,word_read long,read_head _ _ _ bound,← List.map_drop,
          List.drop_left' (write_length 32 a),ih h,fit]
        rfl

theorem encode_of_accepts {sig : DSL.Signature} {args : List Nat}
    (scalar : DSL.Ty.unit ∉ sig.inputs) (typed : sig.accepts args = true) :
    ∃ data, FormalEVM.World.Wire.arguments sig.inputs args = some data := by
  unfold DSL.Signature.accepts at typed
  generalize sig.inputs = types at *
  induction types generalizing args with
  | nil =>
    have h : args = [] := by cases args <;> simp_all
    exact ⟨[],by rw [h]; rfl⟩
  | cons t ts ih =>
    cases args with
    | nil => simp at typed
    | cons a args =>
      simp at scalar typed
      obtain ⟨_,bs⟩ := ih scalar.2 (args := args) (by simpa [typed.1] using typed.2.2)
      simp [FormalEVM.World.Wire.arguments,bs,typed.2.1,Ne.symm scalar.1]

def message : Invocation → Option Input
  | .send _ wei => some ⟨[],wei⟩
  | .abi _ wei sig args .. => do
    let payload ← FormalEVM.World.Wire.arguments sig.inputs args
    return ⟨write 4 (methodID sig.canonical) ++ payload,wei⟩

/-- The callee must declare the requested signature and types. Checking an
    arbitrary string against a four-byte tag alone would allow collisions. -/
def Registered (p : Program) : Invocation → Prop
  | .send .. => True
  | .abi _ _ sig .. => ⟨sig.name,sig.canonical,sig.inputs⟩ ∈ p.endpoints

def Typed : Invocation → Prop
  | .send .. => True
  | .abi _ _ sig xs .. => DSL.Ty.unit ∉ sig.inputs ∧ sig.accepts xs = true

variable {p : Program} {call : Invocation} {i : Input}

theorem message_exists (typed : Typed call) : ∃ i, message call = some i := by
  cases call with
  | send => exact ⟨_,rfl⟩
  | abi =>
    obtain ⟨_,ok⟩ := encode_of_accepts typed.1 typed.2
    simp [message,ok]

theorem canonical (p : Program) : p.endpoints.map Endpoint.canonical = p.canonical := by
  simp [Program.endpoints,Program.canonical,Function.comp_def]

theorem agrees (valid : p.valid = true) (distinct : (p.endpoints.map tag).Nodup)
    (linked : Registered p call) (encoded : message call = some i) :
    i.value = call.amount ∧ route p i = (call.select p,call.args) := by
  cases call with
  | send =>
    obtain rfl := Option.some.inj encoded
    exact ⟨rfl,empty rfl⟩
  | abi to wei sig args dep policy =>
    cases data : FormalEVM.World.Wire.arguments sig.inputs args with
    | none => simp [message,data] at encoded
    | some payload =>
      simp [message,data] at encoded
      subst i
      let ep : Endpoint := ⟨sig.name,sig.canonical,sig.inputs⟩
      have member : ep ∈ p.endpoints := linked
      have yes : p.canonical.contains sig.canonical = true := by
        rw [List.contains_iff_mem,← canonical]
        exact List.mem_map_of_mem (f := Endpoint.canonical) member
      simp only [Invocation.amount,Invocation.select,yes,↓reduceIte,Invocation.args,true_and]
      apply (named_iff valid distinct member).mpr
      exact ⟨by simp,read_head 4 _ _ (methodID_lt sig.canonical),by
        rw [List.drop_left' (write_length 4 _)]
        exact arguments data⟩

/-- A registered child can be classified from actual bytes, retaining the
    source-level call graph, payment, rollback and visibility obligations. -/
theorem edge_iff {net : Network} {o : Origin} {w final : DSL.Service.World} {r : Answer}
    (valid : p.valid = true) (distinct : (p.endpoints.map tag).Nodup)
    (linked : Registered p call) (encoded : message call = some i)
    (code : net.code call.target = some p) (allowed : o.allowed w call) :
    net.Edge o w call r final ↔
    ∃ rs out t after,
      p.admits (route p i).1 {(o.ambient w call) with value := i.value}
        {(o.context w call) with args := (route p i).2} rs out t ∧
      net.Trace (o.child call) (w.pay o.caller call) out.trace after ∧
      r = call.observe out.result ∧ final = DSL.Service.World.settle w after call.target t out.result ∧
      (call.static o.static = true → final = w) := by
  obtain ⟨paid,named⟩ := agrees valid distinct linked encoded
  rw [paid,named]
  exact Network.Edge.service_iff code allowed

end FormalEVM.IR.ServiceRoute
