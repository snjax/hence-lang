import ClientGate
import ClientMemory

namespace FormalEVM.Bridge.Pure.Client
open Ethereum (State UInt256)
open FormalEVM.EVM FormalEVM.Proof LibraryClient
open FormalEVM.World (Address)
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

variable {sig : Nat} {a : Address} {i : Input} {s : State} {fuel : Nat}
    {j : World.Execution.State} {f : World.Frame}

structure Context (s : State) (j : World.Execution.State) (f : World.Frame)
    (sig : Nat) (a : Address) : Prop where
  entry : Entry (runtime sig a) s
  args : input s = World.Pure.input f
  budget : gas s = f.gas
  depth : s.executionEnv.depth.val = j.depth
  warm : s.substate.accessedAccounts.contains a = j.warm a

theorem Context.ready (h : Context s j f sig a) :
    Ready (runtime sig a) (World.Pure.input f) {} s := by
  have e := h.entry
  exact ⟨e.installed,h.args,e.initial,e.active,by rw [length]; decide, h.args ▸ e.length⟩

theorem prefixPath (bound : sig < 2^32) (accepted : accepts sig i) :
    Span (runtime sig a) i {} 87 ⟨53,[a.val,0,68,0,32],LibraryCall.mem i.data⟩ := by
  have start := gate (a:=a) i bound
  rw [ite_eq_left accepted] at start
  have take : Span (runtime sig a) i ⟨25,[0,0,68],[]⟩ 21 ⟨26,[],LibraryCall.mem i.data⟩ :=
    .first (fee:=21) (copy rfl accepted.1.2) (by decide) (.refl _)
  exact ((start.trans copier).trans take).trans setup

theorem beforeCall (h : Context s j f sig a) (enough : gas s < fuel)
    (bound : sig < 2^32) (accepted : accepts sig (World.Pure.input f)) :
    if f.gas < 89 then reference s fuel = .error .OutOfGass else
      ∃ t n, Static.Aligned t (prepared j f a) a ∧ Untouched s t ∧
        gas t < n ∧ reference s fuel = reference t n := by
  have p := (prefixPath (a:=a) bound accepted).run h.ready enough
  have available := h.budget
  by_cases low : gas s < 87
  · rw [ite_eq_left low] at p
    rwa [ite_eq_left (by omega : f.gas < 89)]
  rw [ite_eq_right low] at p
  obtain ⟨t,(_|n),ready,same,left,room,eq⟩ := p
  · omega
  obtain ⟨u,step,valid,spent,last⟩ := request rfl (by simp) ready
  rw [eq]
  split
  · rw [ite_eq_left (by omega : gas t < 2)] at step
    exact fail step
  rw [ite_eq_right (by omega : ¬ gas t < 2)] at step
  have env := last.env.trans same.env
  have sub := last.substate.trans same.substate
  refine ⟨u,n,⟨?_,by rw [env,h.depth]; rfl,by rw [sub,h.warm]; rfl,?_,?_⟩,
    ⟨last.accounts.trans same.accounts,sub,env⟩,by omega,resume step last.env⟩
  · change gas u = f.gas - 89
    omega
  · rw [valid.projected,show gas t-2 = f.gas-89 by omega]
    rfl
  · apply (Word.eq_nat _ _).mpr
    rw [valid.active]
    change words (LibraryCall.mem f.data).length = 3
    rw [LibraryCall.mem_length]
    rfl

end FormalEVM.Bridge.Pure.Client
