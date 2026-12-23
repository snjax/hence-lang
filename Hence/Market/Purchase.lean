import Hence.Market.Layout
import Hence.Market.Done
import Hence.World.GatedStorage
import Hence.World.GateWrites
import Hence.Proof.Blocks

namespace Hence.Market
open World World.Execution
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

def ethPurchase (owner caller sold eth : Nat) : EVM.Storage.Log :=
  ⟨owner,[0x7f4091b46c33e918a0f3aa42307641d17bb67029427a5369e54b353984238705,
    caller,sold,eth],[]⟩

def withPurchase (p : Process) (sold eth : Nat) :=
  let j := p.journal
  let l := j.ledger.state
  let event := ethPurchase p.env.owner p.env.sender sold eth
  {j with ledger := {j.ledger with state := {l with logs := l.logs ++ [event]}}}

def settled (p : Process) (sold eth : Nat) :=
  writeTransient (withPurchase p sold eth) p.env.owner 0 0

private theorem paidLog (i : EVM.Input) (e : EVM.Storage.Env) (s : EVM.Storage.State)
    (sold eth n : Nat) (tail : List Nat) (m : EVM.Bytes) (room : tail.length ≤ 1017)
    (rw : e.static = false) :
    EVM.Storage.Plain code i e ⟨Layout.ethPaid,sold::eth::n::tail,m⟩ s 1896 ⟨1493,n::tail,m⟩
      {s with logs := s.logs ++ [ethPurchase e.self e.caller sold eth]} := by
  let tag := EVM.read 32 (code.drop (Layout.ethPaid + 3))
  refine EVM.Storage.first (g:=1) (b:=⟨(Layout.ethPaid + 1),sold::eth::n::tail,m⟩) (t:=s) rfl (by simp; omega) ?_
  refine EVM.Storage.first (g:=2) (b:=⟨(Layout.ethPaid + 2),e.caller::sold::eth::n::tail,m⟩) (t:=s) rfl (by simp; omega) ?_
  refine EVM.Storage.first (g:=3) (b:=⟨(Layout.ethPaid + 35),tag::e.caller::sold::eth::n::tail,m⟩) (t:=s) rfl (by simp; omega) ?_
  refine EVM.Storage.first (g:=2) (b:=⟨(Layout.ethPaid + 36),0::tag::e.caller::sold::eth::n::tail,m⟩) (t:=s) rfl (by simp; omega) ?_
  refine EVM.Storage.first (g:=2) (b:=⟨(Layout.ethPaid + 37),0::0::tag::e.caller::sold::eth::n::tail,m⟩) (t:=s) rfl (by simp; omega) ?_
  let s' := {s with logs := s.logs ++ [ethPurchase e.self e.caller sold eth]}
  refine EVM.Storage.first (g:=1875) (b:=⟨(Layout.ethPaid + 38),n::tail,m⟩) (t:=s') ?_ (by simp; omega) ?_
  · change EVM.Storage.extra 0xa4 e ⟨(Layout.ethPaid + 37),0::0::tag::e.caller::sold::eth::n::tail,m⟩ s = _
    simp only [EVM.Storage.extra,rw,Bool.false_or, List.length_cons,show
      ¬ (tail.length+1+1+1+1+1 < 0xa4 - 0xa0) by omega]
    rfl
  refine EVM.Storage.first (g:=3) (b:=⟨(Layout.ethPaid + 41),1493::n::tail,m⟩) (t:=s') rfl (by simp; omega) ?_
  refine EVM.Storage.first (g:=8) (b:=⟨1493,n::tail,m⟩) (t:=s')
    (EVM.Storage.jump rfl (by rw [destinations]; decide)) (by simp; omega) ?_
  exact .refl _ _

private theorem emitLog {p : Process} {sold eth n : Nat} {tail : List Nat} {m : Bytes}
    (img : image p = code) (cpu : p.cpu = ⟨Layout.ethPaid,sold::eth::n::tail,m⟩)
    (room : tail.length ≤ 1017) (rw : p.env.readOnly = false) :
    Gate.Linear p 1896 (next p 1896 ⟨1493,n::tail,m⟩ (withPurchase p sold eth)) := by
  have path := paidLog (Pure.input p.env) (context p.journal p.env) (project p.journal p.env.owner)
    sold eth n tail m room rw
  rw [← img,← cpu] at path
  have h := Gate.Linear.storage (p:=p) path
  have patchEq := patch_project (withPurchase p sold eth) p.env.owner
  unfold applyStorage at h
  rw [← patchEq]
  exact h

/-- The shared EthPurchase event, transient unlock and return of one ABI word
    for both direct and routed exchanges. The caller's unused stack suffix
    and previous scratch memory can vary independently. -/
theorem ethPaid {p : Process} {sold eth n : Nat} {tail : List Nat} {m : Bytes}
    (img : image p = code) (cpu : p.cpu = ⟨Layout.ethPaid,sold::eth::n::tail,m⟩)
    (room : tail.length ≤ 1017) (allocated : 32 ≤ m.length) (rw : p.env.readOnly = false)
    (j : State) :
    eval j p = Gate.finalResult j p 2023 (settled p sold eth) (.returned (EVM.write 32 n)) := by
  let q := next p 1896 ⟨1493,n::tail,m⟩ (withPurchase p sold eth)
  have path : Gate.Linear p 1896 q := emitLog img cpu room rw
  exact path.finish (done (p:=q) (v:=n) (xs:=tail) (m:=m) img rfl allocated (by omega) rw j)

end Hence.Market
