import FormalEVM.Token.Reserved
import FormalEVM.DSL.TokenSource.Migration

namespace FormalEVM.Token.Fixed
open EVM DSL.TokenSource

structure Version where
  params : Parameters
  init : Bytes
  runtime : Bytes

def Version.spec (v : Version) := model v.params

structure Migration (a b : Version) : Prop where
  compatible : Compatible a.params b.params
  source : Conforms a.spec a.init a.runtime
  target : Conforms b.spec b.init b.runtime

variable {a b : Version} {s t : DSL.State} {keys : Scope} {st : Storage.State}

theorem migrate {p q : Parameters} (h : Compatible p q) (r : Reachable (model p) s) :
    Reachable (model q) s := by
  induction r with
  | deploy init => exact .deploy ((h.initial _ _ _ _).mp init)
  | call _ step ih =>
    rcases h.advance step with eq | next
    · rw [eq]
      exact ih
    · exact .call ih next

theorem Migration.states (h : Migration a b) : Reachable a.spec s ↔ Reachable b.spec s :=
  ⟨migrate h.compatible, migrate h.compatible.symm⟩

theorem Migration.common (h : Migration a b) {name : String} (hn : name ≠ "name")
    (hs : name ≠ "symbol") (ctx : DSL.Context) (out : DSL.Outcome) :
    a.spec.admits name ctx [] out t ↔ b.spec.admits name ctx [] out t :=
  h.compatible.common hn hs _ _ _ _

/-- Covers the tracked logical cells and a disjoint control word. The word
    is outside the token's representation, even when it is zero. -/
structure Stored (v : Version) (keys : Scope) (tag value : Nat) (st : Storage.State)
    (s : DSL.State) : Prop where
  valid : Reachable v.spec s
  rep : Represents keys st s
  marker : st.current tag = value
  reserved : ∀ c, keys c → tag ≠ c.slot

variable {tag value : Nat}

theorem Stored.activate {e : Storage.Env} (r : Stored a keys tag value st s) (h : Migration a b) :
    Stored b keys tag 1 (st.store e tag 1) s ∧
      ∀ k, k ≠ tag → (st.store e tag 1).current k = st.current k := by
  refine ⟨⟨h.states.mp r.valid,?_,by simp [Storage.State.store],r.reserved⟩,
    fun _ apart => Storage.State.store_other _ _ apart⟩
  intro c hc
  change (st.store e tag 1).current c.slot = _
  rw [Storage.State.store_other _ _ (Ne.symm (r.reserved c hc))]
  exact r.rep c hc

inductive Fits : Result → Prop where
  | exception : Fits .exception
  | revert {bs left} (bound : List.length bs ≤ 100) : Fits (.done true bs left)
  | success {bs left} (bound : List.length bs ≤ 96) : Fits (.done false bs left)

/-- The selected implementation runs with the caller, owner and storage
    of the proxy. Every budget has the same typed DSL outcome before the
    gas check. The outer frame can still roll back a successful child. -/
inductive Response (v : Version) (keys : Scope) (i : Input) (e : Storage.Env) (gas : Nat)
    (st : Storage.State) (s : DSL.State) : DSL.State → Prop where
  | invalid (bad : ∀ m, ¬ Decodes m i)
      (run : ∃ cost, ∀ g, Storage.run v.runtime i e g st =
        ((Bill.mk cost true []).settle g,st)) : Response v keys i e gas st s s
  | valid {m : Method} {out : DSL.Outcome} {t : DSL.State}
      (ok : Decodes m i) (only : ∀ other, Decodes other i → m = other)
      (rule : ∀ x y, Admits v.spec m i e s x y ↔ x = out ∧ y = t)
      (path : ReceiptFor v.runtime keys (method m).output i e st s out t) :
      Response v keys i e gas st s (advance s t (Storage.run v.runtime i e gas st).1)

variable {i : Input} {e : Storage.Env} {gas : Nat}

theorem Stored.dispatch (r : Stored a keys tag value st s)
    (h : Conforms a.spec a.init a.runtime) (sender : e.caller < 2^160)
    (layout : ∀ m, Decodes m i → Covers keys i e m) (budget : Nat) :
    ∃ t, Response a keys i e budget st s t := by
  rcases h.methods keys i e st s r.valid sender r.rep layout with
    ⟨bad,path⟩ | ⟨_,ok,only,_,_,rule,path⟩
  · exact ⟨_,.invalid bad path⟩
  · exact ⟨_,.valid ok only rule path⟩

theorem Response.persist (run : Response a keys i e gas st s t)
    (r : Stored a keys tag value st s) (apart : ¬ Writable i e tag) :
    let result := Storage.run a.runtime i e gas st
    Fits result.1 ∧ Stored a keys tag value result.2 t := by
  dsimp only
  cases run with
  | invalid _ path =>
    obtain ⟨_,exec⟩ := path
    rw [exec,Bill.settle]
    split
    · exact ⟨.exception,r⟩
    · exact ⟨.revert (Nat.zero_le 100),r⟩
  | @valid m out target _ _ rule path =>
    have valid : Reachable a.spec target := .call r.valid ((rule out target).mpr ⟨rfl,rfl⟩)
    cases path with
    | commit wire _ post keeps _ exec =>
      rw [exec]
      split
      · exact ⟨.exception,r⟩
      · exact ⟨.success wire.bounded,⟨valid,post,(keeps tag apart).trans r.marker,r.reserved⟩⟩
    | revert error _ exec =>
      rw [exec]
      split
      · exact ⟨.exception,r⟩
      · exact ⟨.revert error.bounded,r⟩
    | readonly _ exec =>
      rw [exec]
      exact ⟨.exception,r⟩

end FormalEVM.Token.Fixed
