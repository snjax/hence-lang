import Client

namespace FormalEVM.Bridge.Pure.Client
open Ethereum (State UInt256 ExecutionEnv Substate AccountMap)
open FormalEVM.EVM FormalEVM.Proof LibraryClient
open FormalEVM.World (Address)
set_option maxHeartbeats 1000000

variable {lib : DSL.Contract} {init rt : Bytes} {base total : Nat} {early unknown : Input → Nat}
    {rs : List LibraryABI.Row} {r : LibraryABI.Row}
    {a : Address} {σ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : UInt256}

/-- Only the caller's depth and the warm set influence the invoice.
    No model of storage or assumptions about other addresses are needed. -/
def ambient (A : Substate) (I : ExecutionEnv) : World.Execution.State :=
  {ledger := {state := {}},depth := I.depth.val,warm := fun x => A.accessedAccounts.contains x}

def requestFrame (I : ExecutionEnv) (g : UInt256) : World.Frame :=
  ⟨I.codeOwner,I.codeOwner,I.source,I.weiValue.toNat,I.calldata.data.toList,g.toNat,!I.perm⟩

abbrev FrameResult := Except Ethereum.EVM.ExecutionException
  (Ethereum.ExecutionResult (AccountMap × UInt256 × Substate))

def Applied (σ : AccountMap) (A : Substate) (a : Address) (o : World.Execution.Outcome)
    (out : FrameResult) : Prop :=
  match o.exit with
  | .exception => out = .error .OutOfGass ∧ o.gasLeft = 0
  | .refused => False
  | .returned data => ∃ k : UInt256, k.toNat = o.gasLeft ∧
      out = .ok (.success (σ,k,A.addAccessedAccount a) (packed data))
  | .reverted data => ∃ k : UInt256, k.toNat = o.gasLeft ∧ out = .ok (.revert k (packed data))

theorem xi (row : LibraryABI.Entry lib rs r)
    (runLib : Implements rt (LibraryABI.invoice rs early unknown))
    (code : I.code.data.toList = runtime r.id a)
    (installed : Installed σ a rt) (small : I.calldata.data.toList.length < modulus) (g : UInt256)
    (A : Substate) :
    Applied σ A a (report r a (ambient A I) (requestFrame I g))
      (Ethereum.EVM.Ξ .cancun σ g A I) := by
  let s := { (default : State) with
    accountMap := σ, executionEnv := I, substate := A, machineState.gasAvailable := .ofUInt256 g }
  have h : Context s (ambient A I) (requestFrame I g) r.id a :=
    ⟨⟨code,rfl,rfl,small⟩,rfl,rfl,rfl,rfl⟩
  have proof := clientReport row runLib h installed (Nat.lt_succ_self g.toNat)
  rw [Ethereum.EVM.Ξ]
  simp only [Bind.bind,Except.bind]
  unfold Reported reference at proof
  unfold Applied
  cases e : (report r a (ambient A I) (requestFrame I g)).exit with
  | refused => rw [e] at proof; exact proof
  | exception =>
    rw [e] at proof
    obtain ⟨eq,_,left⟩ := proof
    simp only [s] at eq
    rw [eq]
    exact ⟨rfl,left⟩
  | returned data =>
    rw [e] at proof
    obtain ⟨_,t,bytes,eq,output,left,same,sub,_⟩ := proof
    simp only [s] at eq same sub
    rw [eq]
    exact ⟨t.machineState.gasAvailable.toUInt256,left,by simp only [same,sub,packed_eq output]⟩
  | reverted data =>
    rw [e] at proof
    obtain ⟨_,k,bytes,eq,output,left⟩ := proof
    simp only [s] at eq
    rw [eq]
    exact ⟨k,left,by rw [packed_eq output]⟩

theorem Applied.success {o : World.Execution.Outcome} {out : FrameResult}
    (h : Applied σ A a o out) (bs : Bytes) :
    (∃ k, out = .ok (.success (σ,k,A.addAccessedAccount a) (packed bs))) ↔
      o.exit = .returned bs := by
  unfold Applied at h
  cases eq : o.exit with
  | exception => rw [eq] at h; simp [h.1]
  | refused => rw [eq] at h; exact h.elim
  | reverted data =>
    rw [eq] at h
    obtain ⟨_,_,eq⟩ := h
    simp [eq]
  | returned data =>
    rw [eq] at h
    obtain ⟨k,_,answer⟩ := h
    constructor
    · rintro ⟨n,other⟩
      rw [answer] at other
      have bytes : packed data = packed bs :=
        (Ethereum.ExecutionResult.success.inj (Except.ok.inj other)).2
      have := congrArg (fun b : ByteArray => b.data.toList) bytes
      simp at this
      rw [this]
    · rintro e
      cases e
      exact ⟨k,answer⟩


variable {j : World.Execution.State} {f : World.Frame}

private theorem finishReturned (j t : World.Execution.State) (g : Nat) (ok : Bool) (data : Bytes)
    (seen : List World.Execution.Observation) (bs : Bytes) :
    (finish j t g ok data seen).exit = .returned bs ↔
      ok = true ∧ data = bs ∧ 19 ≤ g := by
  cases ok <;> unfold finish refuse <;> split_ifs <;> simp_all

def Paid (r : LibraryABI.Row) (a : Address) (j : World.Execution.State) (f : World.Frame) : Prop :=
  let p := prepared j f a
  j.depth + 1 ≤ 1024 ∧ 89 + LibraryCall.fee p a + r.success + 19 ≤ f.gas ∧
    r.success ≤ LibraryCall.grant p a

theorem clientReturn (bs : Bytes) :
    (report r a j f).exit = .returned bs ↔
      accepts r.id (World.Pure.input f) ∧
      (∃ n, output r.method (World.Pure.input f) = some n ∧ write 32 n = bs) ∧
      Paid r a j f := by
  have depth : (prepared j f a).journal.depth = j.depth := rfl
  have gasEq : (prepared j f a).env.gas = f.gas - 89 := rfl
  unfold report
  split
  next hit =>
    dsimp only [Paid]
    rw [gasEq]
    split
    next low => simp only [reduceCtorEq, false_iff]; omega
    next enough =>
      rw [finishReturned]
      cases eq : output r.method (World.Pure.input f) with
      | none =>
        simp only [LibraryABI.charge,eq,LibraryCall.reply,depth,hit]
        split_ifs <;> simp
      | some n =>
        simp only [LibraryABI.charge,eq,LibraryCall.reply,depth,hit]
        split_ifs <;> simp <;> omega
  next miss =>
    unfold refuse
    split <;> simp [miss]


/-- The caller's own address is the library's sender, even in a delegated client frame. -/
def libraryContext (r : LibraryABI.Row) (f : World.Frame) (s : DSL.State) : DSL.Context :=
  { args := World.Surface.args r.method.toSignature (World.Pure.input f), sender := f.owner.val
    static := true, read := s }

private theorem admitted (cert : LibraryABI.Certified lib init rt base total early unknown rs)
    (mem : r ∈ rs) (hit : World.Surface.Matches r.method.toSignature (World.Pure.input f))
    (s : DSL.State) (n : Nat) :
    lib.admits r.method.name (libraryContext r f s) [] ⟨.success n,[]⟩ s ↔
      output r.method (World.Pure.input f) = some n := by
  obtain ⟨_,_,relation,_⟩ := cert.method mem hit
  have fit : DSL.Ty.address.fits f.owner.val = true := decide_eq_true f.owner.isLt
  rw [relation (libraryContext r f s) rfl fit]
  cases output r.method (World.Pure.input f) <;> simp [DSL.Outcome.ofValue,libraryContext,eq_comm]

/-- Total EVMLean frame result, with an observable success iff the sole exported
    ABI method admits this answer and both gas budgets and depth permit it. -/
def Public (_ : LibraryABI.Certified lib init rt base total early unknown rs) : Prop :=
  ∀ r ∈ rs, ∀ (a : Address) (σ : AccountMap) (I : ExecutionEnv) (A : Substate) (g : UInt256),
    I.code.data.toList = runtime r.id a → Installed σ a rt →
    I.calldata.data.toList.length < modulus →
    let j := ambient A I
    let f := requestFrame I g
    let i := World.Pure.input f
    let out := Ethereum.EVM.Ξ .cancun σ g A I
    Applied σ A a (report r a j f) out ∧
    ∀ (s : DSL.State) (bs : Bytes),
    (∃ k, out = .ok (.success (σ,k,A.addAccessedAccount a) (packed bs))) ↔
      World.Surface.Decodes lib r.method.toSignature i ∧ World.Surface.Single lib i ∧
      (∃ n, lib.admits r.method.name (libraryContext r f s) [] ⟨.success n,[]⟩ s ∧
        write 32 n = bs) ∧ Paid r a j f

theorem publicFrames (cert : LibraryABI.Certified lib init rt base total early unknown rs)
    (runLib : Implements rt (LibraryABI.invoice rs early unknown)) : Public cert := by
  intro r mem a σ I A g code installed small j f i out
  have row := cert.checked _ mem
  have applied := xi row runLib code installed small g A
  refine ⟨applied,?_⟩
  intro s bs
  rw [applied.success,clientReturn]
  constructor
  · rintro ⟨hit,⟨n,value,data⟩,paid⟩
    have sig := (row.decodes i).mpr hit
    exact ⟨⟨(cert.members _).mpr ⟨r,mem,rfl⟩,sig⟩,cert.one mem sig,
      ⟨n,(admitted cert mem sig s n).mpr value,data⟩,paid⟩
  · rintro ⟨⟨_,sig⟩,_,⟨n,h,data⟩,paid⟩
    exact ⟨(row.decodes i).mp sig,⟨n,(admitted cert mem sig s n).mp h,data⟩,paid⟩

end FormalEVM.Bridge.Pure.Client
