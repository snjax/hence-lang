import FormalEVM.IR.Auto.Batch.PairScope

/-! Certify a series that has already executed. Unlike PairHistory.Total,
this does not establish the existence of a receipt for an arbitrary peer.
The actual run supplies the outcome for every classified invocation. -/
namespace FormalEVM.IR.Auto.Batch
open EVM World.Execution DSL.Fixed FrameProof Coverage

variable {σ : Type} {guarded : Bool} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
  {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
  {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
  {gs : List (Group σ)} {r w : List Nat} {live : LP.Scope}
  {calls : List Invocation} {receipts : List Outcome} {final : State}

namespace PairHistory

theorem executed {j : State} {addr : World.Address} {a : σ}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (initial : Linked addr j.ledger.code code (Ready live slots pairs safe) j a)
    (native : World.Calls.precompile addr = false)
    (direct : ∀ i ∈ calls, Direct addr i.frame)
    (sep : LP.Separate live) (scope : ∀ i ∈ calls, Covers ds r w live i.frame)
    (ran : series calls j = some (receipts,final))
    (policy : guarded = false → localRows gs = true := by intro h; contradiction) :
    ∃ b, Explains (Linked addr j.ledger.code code (Ready live slots pairs safe))
      (ReceiptAt guarded p events slots pairs ds (groups gs r w)) calls j a receipts final b ∧
      Linked addr j.ledger.code code (Ready live slots pairs safe) final b ∧ DSL.Fixed.History ds a b := by
  have one : ∀ {k z f o}, Linked addr j.ledger.code code (Ready live slots pairs safe) k z →
      Direct addr f ∧ Covers ds r w live f → World.Execution.run k f = some o →
      ∃ b, ReceiptAt guarded p events slots pairs ds (groups gs r w) k z f o b ∧
        Linked addr j.ledger.code code (Ready live slots pairs safe) o.pending b := by
    rintro k z f o h ⟨⟨image,owner⟩,covered⟩ actual
    have pre : Ready live slots pairs safe z (project k f.owner) := owner.symm ▸ h.1.2
    obtain ⟨classified,effect⟩ := dispatch (j := k) (f := f) cert policy
      (fun _ busy => busy (owner.symm ▸ h.2.2))
      (image.symm ▸ h.1.1) (image.symm ▸ native) (image.trans owner.symm) pre covered
    obtain ⟨b,transition,post⟩ := close cert sep pre (effect o actual)
    have same := Remote.keepImages h.2.1 actual
    refine ⟨b,⟨actual,classified,transition⟩,⟨?_,owner ▸ post⟩,same,?_⟩
    · rw [same,← h.2.1]; exact h.1.1
    cases transition with
    | abort _ back => rw [back]; exact h.2.2
    | commit _ _ _ _ _ _ _ _ _ release => rwa [owner] at release
  obtain ⟨b,path,last⟩ := explainSupported
    (fun h _ => ⟨⟨h.1.1,h.1.2.same rfl⟩,h.2.1,rfl⟩)
    one initial (fun i hi => ⟨direct i hi,scope i hi⟩) ran
  exact ⟨b,path,last,source path⟩

end PairHistory

open PairHistory

theorem PairCertificate.executed
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    {request : Creation.Request} {data runtime : Bytes} {s : Storage.State} {fee : Nat}
    {peers : World.Calls.Ledger Accounts} {op : Opening}
    (deployed : Creation.run (boot ++ data) request = .created runtime s fee)
    (native : World.Calls.precompile request.addr = false)
    (direct : ∀ i ∈ calls, Direct request.addr i.frame)
    (sep : LP.Separate live) (scope : ∀ i ∈ calls, Covers ds r w live i.frame)
    (ran : series calls (Creation.activate request.addr runtime s peers op) = some (receipts,final))
    (policy : guarded = false → localRows gs = true := by intro h; contradiction) :
    request.value = 0 ∧ plan.acceptsLength data.length ∧ runtime = code ∧
    ∃ a b, Timed.invoke ctor request (decode plan.types.length data) = .done a ∧
      Timed.Exact (slots a) s ∧ safe a ∧ pairs a = (fun _ _ => 0) ∧
      Explains (Linked request.addr (fun x => if x = request.addr then code else peers.code x)
        code (Ready live slots pairs safe)) (ReceiptAt guarded p events slots pairs ds (groups gs r w))
        calls (Creation.activate request.addr runtime s peers op) a receipts final b ∧
      Linked request.addr (fun x => if x = request.addr then code else peers.code x)
        code (Ready live slots pairs safe) final b ∧ DSL.Fixed.History ds a b := by
  obtain ⟨empty,len,img,a,source,exactSlots,valid,good,zero⟩ := cert.installed.deployed deployed
  subst runtime
  obtain ⟨image,current⟩ := Creation.activated (addr := request.addr) (code := code)
    (s := s) (peers := peers) (opening := op)
  have ready : Ready live slots pairs safe a s :=
    ⟨PairState.Represents.initial exactSlots zero (cert.disjoint a),valid,good,
      by rw [zero]; exact fun _ _ => (by decide : 0 < modulus)⟩
  obtain ⟨b,path,last,history⟩ := PairHistory.executed (a := a) cert
    ⟨⟨image,ready.same current⟩,rfl,rfl⟩ native direct sep scope ran policy
  exact ⟨empty,len,rfl,a,b,source,exactSlots,good,zero,path,last,history⟩

end FormalEVM.IR.Auto.Batch
