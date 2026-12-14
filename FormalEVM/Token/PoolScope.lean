import FormalEVM.Token.Visit
import FormalEVM.Token.Scope

namespace FormalEVM.Token.PoolScope
open World World.Execution
attribute [local irreducible] arg Cell.slot Cell.key failed dirty sig

/-- A pool frame can read the sender's allowance, collect tokens and pay
    tokens back to the sender. A direct frame uses the ERC-20 decoder. -/
def touched (pool : Nat) (token : Address) (i : Invocation) : List Cell :=
  let sender := i.frame.sender.val
  if i.frame.owner.val = pool then [.balance sender,.balance pool,.allowance sender pool]
  else if i.frame.owner = token then
    (Message.mk (Pure.input i.frame) {caller := sender} i.frame.gas).touched
  else []

def cells (pool creator : Nat) (token : Address) (calls : List Invocation) : List Cell :=
  .balance creator :: calls.flatMap (touched pool token)

def scope (pool creator : Nat) (token : Address) (calls : List Invocation) :=
  tracked (cells pool creator token calls)

def check (pool creator : Nat) (token : Address) (calls : List Invocation) :=
  separated (cells pool creator token calls)

variable {pool creator : Nat} {token : Address} {calls : List Invocation} {i : Invocation}

theorem minted (ok : check pool creator token calls = true) :
    Apart (scope pool creator token calls) (.balance creator) :=
  separated_sound ok (.head _)

private theorem included (mem : i ∈ calls) {c : Cell} (access : c ∈ touched pool token i) :
    scope pool creator token calls c :=
  .tail _ (List.mem_flatMap.mpr ⟨i,mem,access⟩)

theorem indirect (ok : check pool creator token calls = true) (mem : i ∈ calls)
    (owner : i.frame.owner.val = pool) :
    let keys := scope pool creator token calls
    Move.Layout keys i.frame.sender.val pool ∧ keys (.allowance i.frame.sender.val pool) ∧
    Apart keys (.allowance i.frame.sender.val pool) := by
  have inc : ∀ c ∈ [Cell.balance i.frame.sender.val,.balance pool,
      .allowance i.frame.sender.val pool], scope pool creator token calls c := by
    intro c access
    apply included mem
    simpa only [touched,owner,↓reduceIte] using access
  have left := inc _ (.head _)
  have right := inc _ (.tail _ (.head _))
  have auth := inc _ (.tail _ (.tail _ (.head _)))
  exact ⟨⟨left,right,separated_sound ok left,separated_sound ok right⟩,auth,
    separated_sound ok auth⟩

theorem direct (ok : check pool creator token calls = true) (mem : i ∈ calls)
    (diff : token.val ≠ pool) (owner : i.frame.owner = token)
    (target : i.frame.codeAt = token) (external : i.frame.sender.val ≠ pool) :
    External.Visit pool token (scope pool creator token calls) i.frame := by
  refine ⟨owner,target,external,?_⟩
  intro j m dec
  have touched' : touched pool token i = footprint (Pure.input i.frame) (context j i.frame) m := by
    simp only [touched,owner,diff,↓reduceIte]
    rw [Message.touched_valid (m := m) dec]
    cases m <;> rfl
  have inc : ∀ c ∈ footprint (Pure.input i.frame) (context j i.frame) m,
      scope pool creator token calls c := by
    intro c access
    apply included mem
    rwa [touched']
  have sep := @separated_sound _ ok
  cases m <;> simp only [footprint,Covers] at inc ⊢
  all_goals first | trivial | exact inc _ (.head _) | exact sep (inc _ (.head _)) | skip
  · exact ⟨inc _ (.head _),inc _ (.tail _ (.head _)),
      sep (inc _ (.head _)),sep (inc _ (.tail _ (.head _)))⟩
  · exact ⟨⟨inc _ (.head _),inc _ (.tail _ (.head _)),
      sep (inc _ (.head _)),sep (inc _ (.tail _ (.head _)))⟩,
      inc _ (.tail _ (.tail _ (.head _))),sep (inc _ (.tail _ (.tail _ (.head _))))⟩

end FormalEVM.Token.PoolScope
