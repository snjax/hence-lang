import FormalEVM.IR.Auto.ServiceLiquidityResolution
import FormalEVM.IR.Auto.ServiceSwapGas

/-! The LP decoder admits storage reads before the lock. Its exact gas
    varies with the journal. Compose its certified upper bound with any
    continuation at the actual arrival, retaining the remaining gas. -/
namespace FormalEVM.IR.Auto.ServiceLiquidityEntry
open EVM World.Execution ServiceSwapGas ServiceReplay
open World hiding Bytes
open DSL.Service
open scoped Classical
set_option maxRecDepth 14000
set_option maxHeartbeats 450000

variable {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan} {ts : Targets}
  {receiver : Nat} {hs : List Header} {rs : List Decoder}
  {first add remove : Nat} {issueName burnName : String} {l : Layout} {h : Header}
  {j : State} {f : World.Frame} {b : Branch} {z : Cut} {c : Limits} {token : Address}
  {cap tail : Nat} {P : Option World.Execution.Outcome → Prop} {m : Method} {prog : Program}

theorem Resolved.funded (step : Resolved code j f first add remove l h b z cap)
    (img : j.ledger.code f.codeAt = code)
    (lock : Gate.Acquire code (b.pc first add remove))
    (close : ∀ p, Ready code j f first add remove l h b p →
      P (eval j p) → Funded c token p tail (eval j p))
    (ok : P (World.Execution.run j f)) :
    Funded c token (start j f) (115 + cap + max 105 tail) (World.Execution.run j f) := by
  obtain ⟨g,le,_,path⟩ := step
  rw [path (fun _ p => eval j p) (fun _ _ => rfl)] at ok ⊢
  unfold outcome at ok ⊢
  split
  next busy =>
    have eq : some (Gate.refusal j f.gas) = Gate.rejected j (start j f) 120 := by
      simp only [Gate.refusal,Gate.rejected,start]
      by_cases low : f.gas < 120 <;> simp [low]
    rw [eq]
    exact denied (by omega)
  next free =>
    split
    next pass =>
      split
      next low =>
        apply stopped
        change f.readOnly = true ∨ f.gas < _
        exact low.imp_right (by intro lt; omega)
      next paid =>
        let t := arrival j f first add remove b g
        have rw := Bool.eq_false_iff.mpr (fun eq => paid (.inl eq))
        have ready : Ready code j f first add remove l h b t :=
          ⟨img,rfl,by rw [←img] at lock; exact lock,rfl,project_patch _ _ _,rfl,rfl,rw,
            by change 105 ≤ f.gas - 115 - g; omega,free,pass.1,pass.2,rfl,rfl⟩
        simp only [ite_eq_right free,ite_eq_left pass,ite_eq_right paid] at ok
        exact (close t ready ok).localStep (fee:=115+g) rfl rfl
          (by change f.gas ≤ f.gas - 115 - g + _; omega) (by omega)
    next => exact denied (by omega)

def frameBudget (q : Bucket.Plan) (hs : List Header) (issueName burnName : String)
    (l : Layout) (m : Method) (tail : Nat) :=
  115 + m.prefix q hs issueName burnName l + max 105 tail

theorem Paths.frameFunded
    (paths : Paths code hs rs first add remove (GatedBucket.rejectPC q) issueName burnName l)
    (a : Decoding raw deps code q ts receiver hs rs)
    (matched : linked raw deps l issueName burnName = true)
    (src : Translation raw deps prog)
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (Pure.input f) = ServiceRoute.tag (m.endpoint issueName burnName))
    (close : ∀ h p, Ready code j f first add remove l h (m.branch (project j f.owner)) p →
      P (eval j p) → Funded c token p tail (eval j p))
    (ok : P (World.Execution.run j f)) :
    Funded c token (start j f) (frameBudget q hs issueName burnName l m tail) (World.Execution.run j f) := by
  obtain ⟨header,_,_,_,step⟩ := (paths.resolve a matched src m).2 j f img native hit
  refine Resolved.funded step img ?_ (close header) ok
  cases m.branch (project j f.owner)
  · exact paths.seedLock
  · exact paths.addLock
  · exact paths.removeLock

end FormalEVM.IR.Auto.ServiceLiquidityEntry
