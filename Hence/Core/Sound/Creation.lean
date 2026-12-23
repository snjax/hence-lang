import Hence.Core.Sound.Package

/-! A symbolic run of the initcode certifies the creation.

The same executor explores constructors. Its code is the fixed initcode, and
the arguments follow it as unknown bytes. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Execution Storage Sound

namespace Exec

/-- What remains to be shown about one leaf of the initcode. Only a leaf that
    returns matters, since every other one leaves no contract. -/
def Leaf.Builds (P : Package) (init : Bytes) (l : Leaf) : Prop :=
  ∀ [H : Hash] (σ : Val) (o : Order), l.kind = .returned → Package.Order.Lawful P o →
    σ.WF → l.state.holds σ → σ.base = Creation.journal (P.initcode init o) o.request →
    σ.frame.owner = o.request.addr → σ.frame.sender = o.request.sender →
    σ.frame.value = o.request.value →
    (∀ a ∈ l.state.asks, a.bytes σ ∈ σ.asked) → ¬ Collides H P.layout.fieldBits σ.asked →
    l.data.den σ = P.runtime ∧ ∃ s, P.Born o (l.state.logs.reverse.map (SLog.den σ)) s ∧
      Spec.Valid P.spec s ∧
      Represents P.layout σ.asked (l.state.writes.over σ fun _ => 0) (P.cells s)

end Exec

/-- The computed part of a creation certificate and its proof obligations. -/
structure Package.Built (P : Package) (init : Bytes) : Prop where
  explored : ∃ n ls, Exec.exec (Exec.Code.ofBytes init) n {} = .ok ls ∧
    ∀ l ∈ ls, l.plain = true ∧ l.Builds P init

theorem Package.Built.constructor {P : Package} {init : Bytes} (built : P.Built init) :
    P.Constructor init where
  creates := by
    intro H asked o code post used ok known safe done
    obtain ⟨n,ls,run_,good⟩ := built.explored
    unfold Creation.run at done
    unfold createGame at known
    split at done
    · contradiction
    next fits =>
    rw [ite_eq_right fits,Game.asked_bind,Game.asked,List.append_nil] at known
    let c := P.initcode init o
    let j := Creation.journal c o.request
    let f := (Creation.beginFrame c o.request).env
    have small : c.length ≤ 49152 := by
      change (P.initcode init o).length ≤ _; omega
    have image_ : Execution.image (start j f) = c := Creation.image_eq c o.request
    have wf : (Exec.entryVal asked j f).WF := by
      refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le ..) ok.gas,ok.value,fun b => ?_,
        fun _ => Nat.two_pow_pos 256,fun _ _ _ => Nat.two_pow_pos 256,fun _ _ _ => Nat.two_pow_pos 256⟩
      cases b with
      | data => exact Nat.two_pow_pos 256
      | code =>
        change (Execution.image (start j f)).length < _
        rw [image_]; exact Nat.lt_of_le_of_lt small (by decide)
      | reply => exact Nat.two_pow_pos 256
    obtain ⟨σ,ag,wf',l,mem,holds,ends⟩ := Exec.exec_sound run_ wf (fun _ m => absurd m List.not_mem_nil)
      (Nat.succ_pos 0) (by rw [image_]; exact Exec.Code.ofBytes_for init _) (Exec.entry_rep []) j known
    have frame : σ.frame = f := ag.frame
    have base : σ.base = j := ag.base
    have asks : σ.asked = asked := ag.asked
    obtain ⟨plain,builds⟩ := good l mem
    simp only [Exec.Leaf.plain,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at plain
    obtain ⟨⟨ep,out⟩,_⟩ := plain
    change Creation.settle o.request (eval j (start j f)) = _ at done
    cases ends with
    | short stop => rw [stop] at done; cases done
    | fault _ _ _ stop => rw [stop] at done; cases done
    | done q left at_ seen kind stop paid =>
      cases k : l.kind with
      | fault => exact absurd k kind
      | reverted =>
        rw [stop,k] at done
        change Creation.settle o.request (some ⟨j,.reverted _,left,q.observations⟩) = _ at done
        rw [seen] at done
        cases done
      | returned =>
        rw [stop,k] at done
        change Creation.settle o.request (some ⟨q.journal,.returned _,left,q.observations⟩) = _ at done
        rw [seen] at done
        change EVM.Deployment.finish o.request.gas (.done false (l.data.den σ) left,
          project q.journal o.request.addr) = _ at done
        unfold EVM.Deployment.finish at done
        dsimp only at done
        split at done
        case isFalse => contradiction
        injection done with code_ post_ _
        have links := at_.links
        obtain ⟨data,s,born,valid,rep⟩ := builds σ o k ok wf' holds base (by rw [frame]; rfl)
          (by rw [frame]; rfl) (by rw [frame]; rfl) links.asks (by rw [asks]; exact safe)
        have cur : post.current = l.state.writes.over σ fun _ => 0 := by
          have := links.store
          rw [ep,frame] at this
          rw [←post_]
          change q.journal.ledger.state.current f.owner = _
          rw [this]
          change l.state.writes.over σ ((σ.world 0).ledger.state.current σ.frame.owner) = _
          rw [show σ.world 0 = j from base]
          rfl
        have logs : post.logs = l.state.logs.reverse.map (Exec.SLog.den σ) := by
          have := links.logs
          rw [out,show σ.world 0 = j from base] at this
          rw [←post_]
          exact this
        refine ⟨s,logs ▸ born,?_,?_,valid,?_,fun _ _ => Nat.two_pow_pos 256⟩
        · change (if o.request.addr = o.request.addr then code else []) = _
          rw [ite_eq_left rfl,←code_]; exact data
        · change Represents _ _ (if o.request.addr = o.request.addr then post.current else _) _
          rw [ite_eq_left rfl,cur,←asks]; exact rep
        · intro x low
          change (if o.request.addr = o.request.addr then post.current else fun _ => 0) x < _
          rw [ite_eq_left rfl,cur]
          have : ∀ ws : Exec.Writes, ws.over σ (fun _ => 0) x < modulus := by
            intro ws
            induction ws with
            | nil => exact Nat.two_pow_pos 256
            | cons w ws ih =>
              change (if x = w.1.den σ then w.2.den σ else _) < _
              split
              · exact Exec.W.den_lt wf' _
              · exact ih
          exact this _

end Hence.Core
