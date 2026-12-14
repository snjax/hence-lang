import FormalEVM.Proof.LibraryRouter
import FormalEVM.DSL.LibraryForward

/-! Certificate interface for the combined static client and pure library.
Row indices are hints. Every public name, ABI selector and admitted peer
method must agree in order, with both byte images fixed independently. -/
namespace FormalEVM.Proof.LibraryRouter
open World World.Execution DSL.LibraryForward IR.Region
open LibraryABI (Row)
set_option maxHeartbeats 100000

def select (rs : List Row) (ids : List Nat) := ids.filterMap (fun i => rs[i]?)

theorem subset {rs : List Row} {ids : List Nat} : ∀ r ∈ select rs ids, r ∈ rs := by
  intro r mem
  obtain ⟨_,_,found⟩ := List.mem_filterMap.mp mem
  exact List.mem_of_getElem? found

def declared (s : Spec) (a : Address) (r : Row) : Bool :=
  let view := s.member r.method.name
  decide ((s.contract a.val).method r.method.name = some (view.forward a.val)) &&
  decide (view.signature.canonical = r.method.toSignature.canonical)

/-- The only installation conditions at call time are the actual runtimes
and that the caller's code address is ordinary. The peer address is fixed. -/
structure Linked (raw : List Nat) (a : Address) (init rt : Bytes) (base total bad : Nat)
    (ids selectors : List Nat) (lib : DSL.Contract) (boot server : Bytes) (fee price : Nat)
    (early unknown : EVM.Input → Nat) (rs : List Row) : Prop where
  parsed : (parse raw).toOption = some (description raw)
  valid : ((description raw).contract a.val).valid = true
  creation : Deployment.Price ((description raw).contract a.val) init rt base total
  peer : LibraryABI.Certified lib boot server fee price early unknown rs
  target : lib.name = (description raw).target
  ordinary : Calls.precompile a = false
  complete : (select rs ids).length = ids.length
  names : (select rs ids).map (·.method.name) = (description raw).methods
  tags : (select rs ids).map Row.id = selectors
  abi : (select rs ids).all (declared (description raw) a) = true
  program : check rt a (select rs ids) bad = true

variable {raw : List Nat} {a : Address} {init rt : Bytes} {base total bad : Nat}
  {ids selectors : List Nat} {lib : DSL.Contract} {boot server : Bytes} {fee price : Nat}
  {early unknown : EVM.Input → Nat} {rs : List Row} {j : State} {f : Frame}

namespace Linked
variable (d : Linked raw a init rt base total bad ids selectors lib boot server fee price early unknown rs)
include d

theorem runtime (ordinary : Calls.precompile f.codeAt = false)
    (loaded : j.ledger.code f.codeAt = rt) (installed : j.ledger.code a = server) :
    run j f = some (report a bad (select rs ids) j f) :=
  execute d.program d.peer subset ordinary loaded d.ordinary installed

theorem unexposed (ordinary : Calls.precompile f.codeAt = false)
    (loaded : j.ledger.code f.codeAt = rt) (miss : sig (Pure.input f) ∉ selectors) :
    run j f = some (LibraryClient.refuse j f.gas
      (11 + charge Row.id (sig (Pure.input f)) (select rs ids) + 5) []) := by
  apply closed d.program ordinary loaded
  rw [← d.tags] at miss
  refine List.find?_eq_none.mpr ?_
  intro r mem found
  exact miss (List.mem_map.mpr ⟨r,mem,(of_decide_eq_true found).symm⟩)

theorem checked {r : Row} (mem : r ∈ select rs ids) :
    LibraryABI.Entry lib rs r ∧
    ((description raw).contract a.val).method r.method.name =
      some (((description raw).member r.method.name).forward a.val) ∧
    EVM.methodID ((description raw).member r.method.name).signature.canonical = r.id := by
  have entry := d.peer.checked r (subset r mem)
  have abi := List.all_eq_true.mp d.abi r mem
  simp only [declared,Bool.and_eq_true,decide_eq_true_eq] at abi
  exact ⟨entry,abi.1,by rw [abi.2,entry.selectorID]⟩

end Linked

private theorem returned {r : Row} {pc expense : Nat} {data : Bytes}
    (ok : (forward a pc expense r j f).exit = .returned data) :
    ∃ n, output r.method (Pure.input f) = some n ∧ data = EVM.write 32 n := by
  unfold forward at ok
  dsimp only at ok
  split at ok
  · contradiction
  unfold finish at ok
  split at ok
  · contradiction
  split at ok
  next good =>
    unfold LibraryCall.reply at good ok
    split at good
    · contradiction
    rename_i depth
    rw [ite_eq_right depth] at ok
    split at good
    · contradiction
    rename_i budget
    rw [ite_eq_right budget] at ok
    unfold LibraryABI.charge at good ok
    cases e : output r.method (Pure.input f) with
    | none => rw [e] at good; contradiction
    | some n =>
      rw [e] at ok
      exact ⟨n,rfl,by injection ok with t; exact t.symm⟩
  next => contradiction

private theorem within {m : DSL.Method} {i : EVM.Input} {n : Nat} (ty : m.output = .uint)
    (val : output m i = some n) : DSL.Ty.uint.fits n = true := by
  unfold output DSL.Method.outputValue DSL.Expr.output at val
  rw [ty] at val
  change (m.result.eval {args := [x i,y i]}).bind
    (fun v => if DSL.Ty.uint.fits v then some v else none) = some n at val
  cases ev : m.result.eval {args := [x i,y i]} <;> rw [ev] at val
  · contradiction
  simp only [Option.bind_some] at val
  split at val
  next fit => exact (Option.some.inj val) ▸ fit
  next => contradiction

private theorem argsWell {u v : Nat} (a : u < 2^256) (b : v < 2^256) :
    DSL.StaticForward.Args [u,v] 2 := by
  refine ⟨rfl,?_⟩
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact decide_eq_true a
  · exact decide_eq_true b

def Agrees (raw : List Nat) (a : Address) (lib : DSL.Contract) (selected : List Row)
    (f : Frame) (data : Bytes) : Prop :=
    let i := Pure.input f
    ∃ r ∈ selected, LibraryClient.accepts r.id i ∧
      ∃ n, output r.method i = some n ∧ DSL.Ty.uint.fits n = true ∧ data = EVM.write 32 n ∧
      ∀ (ctx : DSL.Context), ctx.args = [x i,y i] → DSL.Ty.address.fits ctx.sender = true →
        ((description raw).contract a.val).admits r.method.name ctx [.returned n]
          (((description raw).member r.method.name).outcome a.val ctx.args (.returned n)) ctx.read ∧
        lib.admits r.method.name ctx [] (DSL.Outcome.ofValue (some n)) ctx.read

/-- Each successful client word has a peer DSL result and a realized
client method with an explicit certified interaction. -/
theorem Linked.success (d : Linked raw a init rt base total bad ids selectors lib boot server
    fee price early unknown rs) (ordinary : Calls.precompile f.codeAt = false)
    (loaded : j.ledger.code f.codeAt = rt) (installed : j.ledger.code a = server)
    {o : Outcome} {data : Bytes} (ran : run j f = some o) (ok : o.exit = .returned data) :
    Agrees raw a lib (select rs ids) f data := by
  unfold Agrees
  have eq := Option.some.inj ((d.runtime ordinary loaded installed).symm.trans ran)
  rw [← eq] at ok
  unfold report at ok
  dsimp only at ok
  split at ok
  · unfold LibraryClient.refuse at ok; split at ok <;> contradiction
  next r hit =>
    split at ok
    next accepted =>
      have mem : r ∈ select rs ids := List.mem_of_find?_eq_some hit
      have matched := List.find?_some hit
      obtain ⟨n,value,wire⟩ := returned ok
      obtain ⟨entry,method,_⟩ := d.checked mem
      have fits := within entry.ret value
      refine ⟨r,mem,⟨accepted,of_decide_eq_true matched⟩,n,value,fits,wire,?_⟩
      intro ctx args caller
      have inputs := show DSL.StaticForward.Args ctx.args 2 by rw [args]; exact argsWell (xWord _) (yWord _)
      constructor
      · exact (admits (r := .returned n) (c := ctx) d.valid method (decide_eq_true (show a.val < 2^160 from a.isLt)) caller inputs
          (show DSL.Forward.WellFormed (.returned n) from fits) _ _).mpr ⟨rfl,rfl⟩
      · exact (entry.relation _ ctx args caller _ _).mpr ⟨by rw [value],rfl⟩
    next => unfold LibraryClient.refuse at ok; split at ok <;> contradiction

/-- The delivery binds the runtime obligations as well as the layout and
source checks. A rejected selector needs no premise about the library. -/
structure Delivery (raw : List Nat) (a : Address) (init rt : Bytes) (base total bad : Nat)
    (ids selectors : List Nat) (lib : DSL.Contract) (boot server : Bytes) (fee price : Nat)
    (early unknown : EVM.Input → Nat) (rs : List Row) : Prop where
  linked : Linked raw a init rt base total bad ids selectors lib boot server fee price early unknown rs
  runtime : ∀ {j : State} {f : Frame}, Calls.precompile f.codeAt = false →
    j.ledger.code f.codeAt = rt → j.ledger.code a = server →
    run j f = some (report a bad (select rs ids) j f)
  unexposed : ∀ {j : State} {f : Frame}, Calls.precompile f.codeAt = false →
    j.ledger.code f.codeAt = rt → sig (Pure.input f) ∉ selectors →
    run j f = some (LibraryClient.refuse j f.gas
      (11 + charge Row.id (sig (Pure.input f)) (select rs ids) + 5) [])
  success : ∀ {j : State} {f : Frame}, Calls.precompile f.codeAt = false →
    j.ledger.code f.codeAt = rt → j.ledger.code a = server →
    ∀ {o : Outcome} {data : Bytes}, run j f = some o → o.exit = .returned data →
    Agrees raw a lib (select rs ids) f data

theorem Linked.package (d : Linked raw a init rt base total bad ids selectors lib boot server
    fee price early unknown rs) :
    Delivery raw a init rt base total bad ids selectors lib boot server fee price early unknown rs :=
  ⟨d,d.runtime,d.unexposed,d.success⟩

end FormalEVM.Proof.LibraryRouter
