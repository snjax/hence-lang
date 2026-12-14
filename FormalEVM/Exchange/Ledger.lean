import FormalEVM.Exchange.State
import FormalEVM.LP.Spend

namespace FormalEVM.Exchange
open EVM IR
open Token (arg)
set_option maxRecDepth 24000
set_option maxHeartbeats 360000

variable {live : LP.Scope} {s t : DSL.State} {st : Storage.State} {e : Storage.Env} {i : Input}
  {m : Method} {k : Token.Method}

private def Keeps (s : DSL.State) (name : String) (r : DSL.Outcome × DSL.State) :=
  r.2 (.scalar name) = s (.scalar name)

private theorem ledgerFrame (k : Token.Method) (e : Storage.Env) (s : DSL.State) (i : Input)
    (name : String) : Keeps s name (LP.result s e i k) := by
  have send (a b n : Nat) (ro : Bool) :
      Keeps s name (DSL.LP.sendResult s a b n ro) := by
    unfold DSL.LP.sendResult
    split <;> first | rfl | split <;> rfl
  have spend (a b c n : Nat) (ro : Bool) :
      Keeps s name (DSL.LP.spendResult s a b c n ro) := by
    unfold DSL.LP.spendResult
    repeat' first | rfl | split
  have approve (a b n : Nat) (ro : Bool) :
      Keeps s name (DSL.LP.approveResult s a b n ro) := by
    unfold DSL.LP.approveResult
    split <;> rfl
  cases k with
  | transfer => rw [LP.result]; exact send _ _ _ _
  | approve => rw [LP.result]; exact approve _ _ _ _
  | transferFrom => rw [LP.result]; exact spend _ _ _ _ _
  | _ => rfl

private theorem outside (st : Storage.State) (ok : LP.Decodes k i) (who : e.caller < 2^160)
    (x : Nat) (special : x = 0 ∨ x = factorySlot) :
    (LP.commit st e i k).current x = st.current x := by
  have key (a : Nat) (h : a < 2^160) : x ≠ LP.units a := by
    unfold LP.units
    unfold factorySlot at special
    omega
  have large (a b : Nat) : x ≠ LP.limit a b := by
    have bound := LP.limit_ge a b
    unfold factorySlot at special
    omega
  cases k with
  | approve =>
    simp only [LP.commit,LP.logged,Storage.State.store,ite_eq_right (large _ _)]
  | transfer =>
    have addr := ok.first (by simp)
    simp only [LP.commit,LP.logged,LP.moved,LP.credited,LP.debited,
      Storage.State.store,Storage.State.touch,ite_eq_right (key _ addr),ite_eq_right (key _ who)]
  | transferFrom =>
    have a := ok.first (by simp)
    have b := ok.second (by simp)
    simp only [LP.commit,LP.logged,LP.spent,LP.moved,LP.credited,LP.debited,
      Storage.State.store,Storage.State.touch,ite_eq_right (large _ _),
      ite_eq_right (key _ a),ite_eq_right (key _ b)]
  | _ => rfl

theorem lpOK (ok : Decodes m i) (link : inherited m = some k) : LP.Decodes k i := by
  have eq : (method m).toSignature = (LP.method k).toSignature := by
    cases m <;> simp [inherited] at link
    all_goals subst k; rfl
  have args : StaticABI.args (method m) i = Token.arguments k i := by
    cases m <;> simp [inherited] at link
    all_goals subst k; rfl
  have len : StaticABI.size (method m) = 4 + 32 * (LP.method k).inputs.length :=
    congrArg (fun t : DSL.Signature => 4 + 32 * t.inputs.length) eq
  unfold Decodes StaticABI.Decodes at ok
  rw [eq,args,len] at ok
  exact ⟨ok.2.1.1,ok.2.1.2,ok.1,ok.2.2⟩

theorem agreement (link : inherited m = some k)
    (ok : LP.Decodes k i) (v : DSL.Exchange.Valid s) (who : e.caller < 2^160) (o : DSL.Outcome) :
    admits s e i m o t ↔ (o,t) = LP.result s e i k := by
  have present : (DSL.Exchange.ledger.method (method m).name).isSome = true := by
    cases m <;> simp [inherited] at link <;> rfl
  have same : admits s e i m o t ↔ LP.admits s e i k o t ∧ DSL.Exchange.Metadata t := by
    unfold admits
    rw [show DSL.Exchange.program.contract = DSL.Exchange.contract from rfl,DSL.Exchange.inherited v present]
    cases m <;> simp [inherited] at link
    all_goals subst k; rfl
  rw [same, LP.admits_iff ok v.lp who]
  refine ⟨And.left,fun eq => ⟨eq,v.metadata.frame ?_⟩⟩
  intro n
  have h := ledgerFrame k e s i n
  unfold Keeps at h
  rw [← eq] at h
  exact h

private theorem liftEffect {origin : Frame} {c : Bytes} (link : inherited m = some k)
    (ok : LP.Decodes k i) (who : e.caller < 2^160) (v : DSL.Exchange.Valid s)
    (rep : Represents live st s) {r : DSL.Outcome × DSL.State}
    (same : ∀ name, r.2 (.scalar name) = s (.scalar name))
    (effect : LP.RealizationFrom origin c live e i k st s r) : RealizesFrom origin c live e i m st s r := by
  have commits : commit st e i m = LP.commit st e i k := by simp [commit,link]
  have word (x : Nat) : output m x = write 32 x := by
    cases m <;> simp [inherited] at link
    all_goals rfl
  cases effect with
  | failure done => exact .failure done
  | staticViolation ro done => exact .staticViolation ro done
  | success fits valid repr logs done =>
    refine .success fits ⟨valid,v.metadata.frame same⟩ ?_ ?_ ?_ ?_
    · exact fun h => ⟨(same _).trans h.address,(same _).trans h.balance,
        (same _).trans h.timestamp,(same _).trans h.payment⟩
    · rw [commits]
      exact ⟨repr,((outside st ok who _ (.inl rfl)).trans rep.token).trans (same "token").symm,
        ((outside st ok who _ (.inr rfl)).trans rep.factory).trans (same "factory").symm⟩
    · rwa [commits]
    · rwa [commits,word]

theorem verifiedLedger {origin : Frame} {c : Bytes} (link : inherited m = some k) (ok : Decodes m i) (who : e.caller < 2^160)
    (v : DSL.Exchange.Valid s) (rep : Represents live st s)
    (run : LP.RealizationFrom origin c live e i k st s (LP.result s e i k)) :
    VerifiedFrom origin c live e i m st s := by
  have lp := lpOK ok link
  exact ⟨_,_,fun o _ => agreement link lp v who o,
    liftEffect (r := LP.result s e i k) link lp who v rep (ledgerFrame k e s i) run⟩

theorem ledger (link : inherited m = some k) (ok : Decodes m i) (who : e.caller < 2^160)
    (v : DSL.Exchange.Valid s) (rep : Represents live st s) (sep : LP.Separate live)
    (used : Uses live e i m) : Verified live e i m st s := by
  have lp := lpOK ok link
  refine verifiedLedger link ok who v rep ?_
  have p := decode ok e st
  cases m <;> simp [inherited] at link
  all_goals subst k; rw [LP.result]
  · exact LP.totalSupply fragment.toShared p v.lp rep.lp
  · exact LP.balanceOf fragment.toShared p lp v.lp rep.lp
  · exact LP.allowance fragment.toShared p v.lp rep.lp used
  · exact LP.transfer fragment.toShared p lp v.lp rep.lp who
  · exact LP.approve fragment p v.lp rep.lp sep used
  · exact LP.transferFrom fragment p lp v.lp rep.lp sep used

end FormalEVM.Exchange
