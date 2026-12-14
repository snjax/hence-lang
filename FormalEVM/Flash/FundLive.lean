import FormalEVM.Flash.SendLive
import FormalEVM.Flash.Profile

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
open Loan
open DSL.Examples.Token (bal)
variable [ClientSite]
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable {k : Token.Scope} {s t : DSL.State} {j : State} {f : Frame} {n : Nat}

/-- Run the first STATICCALL, send the principal to the borrower and
    expose exactly that borrower at the TSTORE gate. -/
theorem fundLive (profile : Profile k j f)
    (installed : j.ledger.code f.codeAt = Flash.code)
    (ok : Allowed (phaseWord j f) f .loan) (asset : Asset k s j)
    (addr : arg (Pure.input f) 4 = borrowerId) (amount : arg (Pure.input f) 36 = n)
    (nz : n ≠ 0) (limit : n ≤ s (bal 256))
    (child : V1.Child s "transfer" [borrowerId,n] t)
    (room : j.depth + 1 ≤ 1024) (funded : 45000 ≤ f.gas) :
    ∃ p, Funded k s j f borrowerSite n p ∧ Request k s t j f n p ∧
      p.journal.depth = j.depth ∧ f.gas ≤ p.env.gas + 42626 := by
  have pool : f.owner.val = 256 := congrArg Fin.val profile.lender
  have move := profile.keys.move
  have layout : Token.Move.Layout k 256 borrowerId :=
    ⟨move.dest,move.source,move.credit,move.debit⟩
  have rw : f.readOnly = false := ok.2.2.resolve_left (by decide)
  have word : n < EVM.modulus := amount ▸ EVM.read_lt 32 _
  have lock := (enter installed ok).path (by change 335 ≤ f.gas; omega)
  have one := (firstExact (p := beginBody j f .loan) installed rfl amount).resolve_left (by
    rintro ⟨_,low|bad⟩
    · change f.gas - 102 - 133 - 100 < 89 at low; omega
    · exact nz bad)
  have path₁ : Path (start j f) ((cash n).atCall (primed j f)) := lock.trans one.2
  have primedGas : (primed j f).env.gas = f.gas - 424 := by
    change f.gas - 102 - 133 - 100 - 89 = _
    omega
  obtain ⟨x,info,used⟩ := queryLive (c := cash n) (p := primed j f) installed
    (asset.move rfl rfl) rfl (wireCash _ _) rfl room (by omega)
  have primedFrame : FrameOf (primed j f) f := ⟨rfl,rfl,rw,rfl⟩
  let q := (cash n).after (primed j f) x
  change _ ≤ q.env.gas + 4914 at used
  have qFrame := primedFrame.after (cash n) x
  have path₂ := path₁.trans info.checked.2.2
  have qCode := info.checked.program installed
  have qCPU : q.cpu = ⟨211,[],(cash n).output (s (bal 256))⟩ :=
    returnedCPU rfl info.amount
  have two := (offerExact (n := n) (a := borrowerSite) qCode qCPU (qFrame.arg addr)
    (qFrame.arg amount) asset.bound).resolve_left (by
      rintro ⟨_,low|big⟩
      · change q.env.gas < 147 at low; omega
      · exact Nat.not_lt_of_le limit big)
  have path₃ := path₂.trans two.2
  let c := send borrowerSite n (owed s n)
  let u := lending j f n x
  have uFrame : FrameOf u f := qFrame.move 147
  have depth : u.journal.depth = j.depth := rfl
  have gas : u.env.gas = q.env.gas - 147 := rfl
  obtain ⟨y,events,sent,spent⟩ := sendLive (p := u) (due := owed s n) (a := borrowerSite)
    qCode info.asset (uFrame.address pool) uFrame.mutable word layout child
    (by omega) (by omega)
  let out := recipient s j f borrowerSite n x y
  change _ ≤ out.env.gas + 37141 at spent
  have outFrame := uFrame.after c y
  have path₄ : Path (start j f) out := path₃.trans sent.checked.2.2
  have outCode := sent.checked.program qCode
  have outCPU : out.cpu = ⟨294,[],c.output 1⟩ :=
    returnedCPU (c := c) (p := u) (x := y) rfl (sent.checked.2.1.2.2 rfl)
  have path₅ := (expose (a := borrowerSite) (n := n) (due := owed s n) outCode outFrame.mutable outCPU
    (outFrame.arg addr) (outFrame.arg amount) sent.nonzero word).path (by change 180 ≤ out.env.gas; omega)
  refine ⟨out,⟨nz,limit,dueFits asset.bound limit,⟨x,y,t,events,info,sent,rfl⟩,
    ?_,outFrame.owner,outFrame.codeAt,outFrame.mutable,outCode,outFrame.arg addr,path₄.trans path₅⟩,
    ⟨x,y,events,info,sent,rfl⟩,rfl,by omega⟩
  have other : f.owner ≠ c.target := by rw [profile.lender]; exact (by decide : (256:Address) ≠ 30)
  exact (sent.checked.outside other).trans (congrFun info.current f.owner)

end FormalEVM.Flash.Client
