import FormalEVM.Token.ProxyCertificate

namespace FormalEVM.Token.Fixed.Proxy
open World World.Execution Proof.Account.Proxy
attribute [local irreducible] arg Cell.slot Cell.key failed dirty sig
set_option maxHeartbeats 600000

/-- Only the sender and input are needed to reconstruct the footprint.
    Execution itself uses the actual environment of the invocation. -/
def boundary (i : Invocation) : Boundary :=
  ⟨⟨Pure.input i.frame, {caller := i.frame.sender.val}, i.frame.gas⟩,fun _ => false,[],0⟩

def watched (sender : Nat) (calls : List Invocation) (extra : List Cell) :=
  cells sender (calls.map boundary) extra

def check (ks : List Cell) : Bool :=
  separated ks && ks.all fun c => decide (tag ≠ c.slot)

variable {sender : Nat} {calls : List Invocation} {extra : List Cell}
    {ks : List Cell} {p : Shipment} {i : Invocation}

theorem unreserved (ok : check ks = true) : ∀ c, tracked ks c → tag ≠ c.slot :=
  fun c hc => of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 c hc)

theorem covered (ok : check (watched sender calls extra) = true) (mem : i ∈ calls) :
    Layout (tracked (watched sender calls extra)) i.frame := by
  have inside := List.mem_map_of_mem (f := boundary) mem
  have sep := (Bool.and_eq_true_iff.mp ok).1
  have support := supported sep inside i.frame.sender.isLt
  constructor
  · intro j m dec
    have cover := support.2 m dec
    cases m <;> exact cover
  · intro j write
    have writes : Writable (boundary i).message.input (boundary i).message.env tag := write
    obtain ⟨c,access,eq⟩ := Message.writable writes
    exact unreserved ok c (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨boundary i,inside,access⟩)) eq

def Verified (p : Shipment) (l : Calls.Ledger Accounts) (calls : List Invocation)
    (extra : List Cell) :=
  let keys := tracked (watched p.sender.val calls extra)
  ∃ j receipts final last, Flights p.route p.target p.first p.second p.initFirst p.initSecond
    p.initProxy p.firstGas p.secondGas l ⟨p.sender,p.firstGas,[]⟩
    ⟨p.sender,p.secondGas,[]⟩ ⟨p.sender,p.proxyGas,[]⟩ j ∧
    Audit p.route p.target p.first p.second keys calls j
      (startBook p.first p.sender) receipts final last

theorem Lifetime.checked (h : Lifetime p) {l : Calls.Ledger Accounts}
    (free1 : Proof.Account.vacant l p.route.first) (free2 : Proof.Account.vacant l p.route.second)
    (free : Proof.Account.vacant l p.target)
    (direct : ∀ i ∈ calls, Proof.Account.Direct p.target i.frame)
    (ok : check (watched p.sender.val calls extra) = true) :
    Verified p l calls extra := by
  have apart := separated_sound (Bool.and_eq_true_iff.mp ok).1
    (k := .balance p.sender.val) (List.mem_append_left _ (.head _))
  obtain ⟨j,path,_,ready⟩ := h l _ free1 free2 free apart (unreserved ok)
  obtain ⟨rs,post,z,run⟩ := ready calls (fun i mem => ⟨direct i mem,covered ok mem⟩)
  exact ⟨j,rs,post,z,path,run⟩

theorem Lifetime.collision (h : Lifetime p) {l : Calls.Ledger Accounts}
    (free1 : Proof.Account.vacant l p.route.first) (free2 : Proof.Account.vacant l p.route.second)
    (free : Proof.Account.vacant l p.target)
    (direct : ∀ i ∈ calls, Proof.Account.Direct p.target i.frame)
    (bad : ¬ Verified p l calls extra) :
    let ks := watched p.sender.val calls extra
    (∃ a ∈ ks, tag = a.slot) ∨ (∃ a ∈ ks, ∃ b ∈ ks, a.key ≠ b.key ∧ a.slot = b.slot) := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply h.checked free1 free2 free direct
  apply Bool.and_eq_true_iff.mpr
  constructor
  · refine List.all_eq_true.mpr (fun a ha => List.all_eq_true.mpr (fun b hb => ?_))
    apply decide_eq_true
    by_cases eq : a.key = b.key
    · exact .inl eq
    · exact .inr (fun same => no (.inr ⟨a,ha,b,hb,eq,same⟩))
  · exact List.all_eq_true.mpr (fun a ha =>
      decide_eq_true (fun same => no (.inl ⟨a,ha,same⟩)))

end FormalEVM.Token.Fixed.Proxy
