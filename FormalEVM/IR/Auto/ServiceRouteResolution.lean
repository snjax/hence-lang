import FormalEVM.IR.Auto.ServiceRouteEntry
import FormalEVM.IR.Auto.ServiceRouteGuard

/-! Bind each route in the parsed source to the parametrically checked
    entry and its actual price continuation. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution ServiceReplay
open World hiding Bytes
open DSL.Service (Imports Program)
open Market
open scoped Classical
set_option maxRecDepth 14000
set_option maxHeartbeats 550000

namespace ServiceRoutes

variable {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
  {ts : Targets} {receiver find query collect reject gas : Nat} {hs : List Header} {rs : List Decoder}
  {hops : List Hop} {sites : Sites} {settlements : Settlements} {r : Hop}

/-- Width checks come from the actual decoded ABI, independently of the
    test schedule and of the chosen method name. -/
theorem Certificate.addresses
    (c : Certificate raw deps code q ts receiver hs rs hops find sites query collect settlements)
    {p : Program} (src : DSL.Service.Translation raw deps p) (mem : r ∈ hops) (d : Snapshot)
    (caller : d.caller < 2^160) (ok : r.valid d) :
    (address (r.target d)).val = r.target d ∧ (address (r.recipient d)).val = r.recipient d := by
  have routes := c.parsed
  unfold linked at routes
  rw [translated src] at routes
  obtain ⟨entry,_⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).2 r mem)
  obtain ⟨e,_,checks⟩ := List.any_eq_true.mp entry
  unfold Hop.matchesEntry at checks
  simp only [Id.run,pure] at checks
  split at checks <;> try contradiction
  obtain ⟨_,types,same,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp checks).1
  have widths := ok.1
  rw [←same,types] at widths
  constructor
  · unfold Hop.target
    refine addressArg (d:=d) widths _ ?_
    cases t : r.transfer <;> simp [DSL.Exchange.Full.Route.Build.types,Hop.order,t]
  · unfold Hop.recipient
    split
    next yes => exact addressArg (d:=d) widths 4 (by simp [DSL.Exchange.Full.Route.Build.types,Hop.order,yes])
    next => exact addressVal caller

/-- A single claim for all generated routes. The price continuation is only
    required on states reached after the selected peer tests have passed. -/
structure Resolution (raw : List Nat) (deps : Imports) (code : Bytes)
    (q : Bucket.Plan) (ts : Targets) (receiver : Nat) (hs : List Header) (rs : List Decoder)
    (hops : List Hop) (find : Nat) (sites : Sites)
    (query collect : Nat) (settlements : Settlements) (gas : Nat) : Prop where
  routes : Execution raw deps code q ts receiver hs rs hops find sites query collect settlements
  registry : ServiceFind.Certificate code (GatedBucket.rejectPC q) find gas
    (sites .input).1 (sites .output).1
  methods : ∀ {p}, DSL.Service.Translation raw deps p → ∀ r, ∀ mem : r ∈ hops,
    ∀ (j : State) (f : World.Frame) (token factory : Address),
    j.ledger.code f.codeAt = code → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = ServiceRoute.tag r.endpoint →
    f.codeAt = f.owner → j.ledger.balance f.owner < modulus →
    (project j f.owner).current 0 = token.val →
    (r.lookup = true → (project j f.owner).current Find.slot = factory.val) →
    ∀ k : Continue, (∀ b peer recipient, Ready code sites j f r token peer recipient b →
      eval j b = k b peer recipient) →
    ∃ h ∈ hs, h.matchesSource p ts r.endpoint = true ∧ h.before = none ∧
      let d := snapshot (start j f)
      Entered j f (h.accepts d = true ∧ r.valid d) (fun g =>
        (routes.paths r mem).outcome j (atEntry j f g r.reader.finish (r.stack d)) gas factory k)

theorem Execution.resolve
    (routes : Execution raw deps code q ts receiver hs rs hops find sites query collect settlements)
    (registry : ServiceFind.Certificate code (GatedBucket.rejectPC q) find gas
      (sites .input).1 (sites .output).1) :
    Resolution raw deps code q ts receiver hs rs hops find sites query collect settlements gas := by
  refine ⟨routes,registry,?_⟩
  intro p src r mem j f token factory img native hit owner cash slot lookup k resume
  obtain ⟨h,member,matched,early,cost,run⟩ := routes.methods src r mem j f img native hit
  refine ⟨h,member,matched,early,cost,?_⟩
  rw [run]
  split
  next ok =>
    have aligned := eq_of_beq (List.all_eq_true.mp routes.connected r mem)
    have width := routes.toCertificate.addresses src mem (snapshot (start j f)) f.sender.isLt ok.2
    dsimp only
    rw [(routes.paths r mem).arrived registry img owner cash slot lookup
      aligned ok.2 width cost k resume]
  next => rfl

end ServiceRoutes
end FormalEVM.IR.Auto
