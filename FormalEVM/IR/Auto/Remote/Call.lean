import FormalEVM.World.StaticInline
import FormalEVM.IR.Auto.Remote.Core

namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def readCheck (c : EVM.Bytes) (labels : List Nat) (pc d ret : Nat) :=
  Region.sees c pc [.op 90,.op 250] && StaticRead.exactGuard c labels pc d ret

def operands (req : Request) (ret : Nat) (xs : List Nat) :=
  req.target::28::(4+32*req.args.length)::0::32::ret::xs

def encoded (req : Request) := methodID req.method.canonical :: req.args

def readOK (req : Request) :=
  req.method.view = true ∧ req.method.accepts req.args = true ∧
  req.method.outputs = [.scalar .uint] ∧ req.target < 2^160

def checkedRead (c : EVM.Bytes) (labels : List Nat) (pc d : Nat) (r : StaticRead.Resume) :=
  Region.sees c pc [.op 90,.op 250] && r.check c labels pc d

def argsFor (req : Request) (r : StaticRead.Resume) (xs : List Nat) :=
  req.target::28::(4+32*req.args.length)::0::32::r.rest xs

variable {σ : Type} {j : State} {f : World.Frame} {held : Bool} {Q : Postcondition σ}
  {p : Process} {pc d : Nat} {ret : StaticRead.Resume} {xs ws scratch : List Nat} {t : Storage.State} {req : Request}
  {resume : Reply → DSL.Fixed.Flow (Result σ)}

theorem readWindow (req : Request) (scratch : List Nat) :
    ((payload (encoded req ++ scratch)).drop 28).take (calldata req).length = calldata req := by
  change ((payload (methodID req.method.canonical :: (req.args ++ scratch))).drop 28).take _ = _
  rw [packed]
  have all : payload (req.args ++ scratch) = payload req.args ++ payload scratch := by simp [payload]
  rw [all,←List.append_assoc]
  exact List.take_left

theorem Point.callSite (h : Point j f held pc (argsFor req ret xs) (encoded req ++ scratch) t p)
    (site : Region.sees (j.ledger.code f.codeAt) pc [.op 90,.op 250] = true)
    (bound : req.target < 2^160) (room : xs.length ≤ 1017) :
    StaticRead.Site p ⟨req.target,bound⟩ (calldata req) (ret.rest xs) 28 := by
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at site
  have len : (calldata req).length = 4+32*req.args.length := by
    rw [calldata,List.length_append,write_length,payload_size]
  constructor
  · rw [opcode,h.code,h.cpu];exact site.1
  · rw [h.code,h.cpu]
    have op := site.2
    cases eq : (j.ledger.code f.codeAt)[pc+1]? with
    | none => rw [eq] at op; contradiction
    | some b => rw [eq] at op; exact congrArg some (UInt8.toNat_inj.mp op)
  · rw [h.cpu,len]; rfl
  · rw [h.cpu]
    exact readWindow req scratch
  · rw [h.cpu]
    simp [encoded];omega
  · cases ret <;> simp [StaticRead.Resume.rest] <;> omega

theorem Point.resumed {target : Address} {a : Outcome}
    (h : Point j f held pc (argsFor req ret xs) (encoded req ++ scratch) t p)
    (staged : Staged j held p)
    (ran : run (StaticRead.entry p target) (StaticRead.child p target (calldata req)) = some a)
    (full : (Calls.data a.exit).length = 32) :
    let w := EVM.read 32 (Calls.data a.exit)
    let q := ret.back (StaticRead.finish p target (calldata req) (ret.rest xs) a) w xs
    ∃ warm, Point j f held ret.pc (ret.stack w xs) (w::(req.args++scratch)) {t with warm} q ∧ Staged j held q := by
  intro w q
  have ledger : q.journal.ledger = p.journal.ledger := StaticRead.ledger ran (ret.rest xs)
  refine ⟨q.journal.warmSlot f.owner,⟨?_,h.depth,ledger.trans h.ledger,?_,?_⟩,?_⟩
  · unfold q StaticRead.Resume.back StaticRead.finish next
    rw [h.env]
  · rw [←h.slots]
    simp only [project,ledger]
  · change EVM.Frame.mk _ _ (StaticRead.memory p a.exit) = _
    have mem : p.cpu.memory = payload (encoded req ++ scratch) := by rw [h.cpu]
    simp only [encoded,List.cons_append] at mem
    rw [overwritten mem (Nat.le_of_eq full.symm)]
  · exact fun free => ledger.trans (staged free)

theorem At.invokeScratch (ready : Ready j f held) (abi : readOK req)
    (ok : checkedRead (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc d ret = true)
    (small : ret.fits (32 * (encoded req ++ scratch).length)) (room : xs.length ≤ 1017)
    (reverted : resume .reverted = .fail) (malformed : resume .malformed = .fail)
    (cont : ∀ n, n < 2^256 → ∀ warm,
      At j f held Q ret.pc (ret.stack n xs) (n::(req.args++scratch)) {t with warm} (resume (.returned [n]))) :
    At j f held Q pc (argsFor req ret xs) (encoded req ++ scratch) t (.call req resume) := by
  intro p h staged
  obtain ⟨instructions,guard⟩ := Bool.and_eq_true_iff.mp ok
  let target : Address := ⟨req.target,abi.2.2.2⟩
  have site : StaticRead.Site p target (calldata req) (ret.rest xs) 28 :=
    h.callSite instructions abi.2.2.2 room
  have pcEq : p.cpu.pc = pc := by rw [h.cpu]
  rw [StaticRead.Site.resume ret site (d:=d) (by rw [h.code,pcEq];exact guard)
    (by rw [h.cpu]; simp only [payload_size]; exact small)]
  split
  · exact .exhausted
  next enough =>
    have sent : Sent j f held p.observations req p target := by
      refine ⟨abi.1,abi.2.1,abi.2.2.1,rfl,h.owner,h.depth,?_,rfl,Nat.le_of_not_lt enough,⟨_,site⟩,?_,?_,?_⟩
      · rw [h.ledger]; cases held <;> rfl
      · split
        next busy => rw [←h.owner];exact (h.protected ready busy).1
        next free => exact staged (Bool.eq_false_iff.mpr free)
      all_goals
        intro token diff
        rw [h.ledger]
        cases held <;> simp [patch,base,writeTransient,diff]
    split
    next deep =>
      apply Handles.deep sent (by rw [←h.depth];exact deep)
      exact Handles.rejected (p:=StaticRead.declined p target (ret.rest xs)) reverted _
    next depth =>
      have fits : j.depth+1 ≤ 1024 := by rw [←h.depth];omega
      cases ran : run (StaticRead.entry p target) (StaticRead.child p target (calldata req)) with
      | none => exact .unsupported sent fits ran
      | some a =>
        apply Handles.answered sent fits ran
        · intro busy
          have locked := (h.protected ready busy).1
          rintro ⟨d,gate⟩
          have gate : Gate.Installed (p.journal.ledger.code p.env.owner) d := by
            rw [h.owner,h.ledger]; unfold base; split <;> exact gate
          rw [←h.owner]
          exact StaticRead.blocked gate locked ran
        · let q := StaticRead.finish p target (calldata req) (ret.rest xs) a
          change Handles j f held Q q.observations (resume (decode a.exit)) (ret.strict j q xs a.exit)
          unfold StaticRead.Resume.strict decode
          split
          next success =>
            split
            next full =>
              split
              · exact .exhausted
              · obtain ⟨_,point,coherent⟩ := h.resumed staged ran full
                exact cont _ (EVM.read_lt 32 _) _ _ point coherent
            · exact Handles.rejected malformed _
          · exact Handles.rejected reverted _

theorem At.invoke {ret : Nat} (ready : Ready j f held) (abi : readOK req)
    (ok : readCheck (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc d ret = true)
    (room : xs.length ≤ 1017)
    (reverted : resume .reverted = .fail) (malformed : resume .malformed = .fail)
    (cont : ∀ n, n < 2^256 → ∀ warm,
      At j f held Q ret (n::xs) (n::req.args) {t with warm} (resume (.returned [n]))) :
    At j f held Q pc (operands req ret xs) (encoded req) t (.call req resume) := by
  simpa only [List.append_nil,StaticRead.Resume.stack,StaticRead.Resume.pc,argsFor,operands,StaticRead.Resume.rest] using invokeScratch (scratch := []) (ret := .jump ret) ready abi ok True.intro room reverted malformed
    (fun n hn w => by simpa only [List.append_nil,StaticRead.Resume.stack,StaticRead.Resume.pc,argsFor,operands,StaticRead.Resume.rest] using cont n hn w)

end FormalEVM.IR.Auto.FrameProof.Remote
