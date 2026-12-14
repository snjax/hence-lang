import amm.Programs
import dispatch.Classification

namespace AMM
open Dispatch (Input Plan Image Method valid bySelector)
abbrev API := List (ABI.Entry × List ABI.Word)

def selected (api : API) (p : Plan) (entry : ABI.Entry) (d : Input) : Prop :=
  ∃ args k, (api.zip p.ms).find? (fun i => i.1.1.signature == entry.signature) =
      some ((entry,args),k) ∧ d.sig = k.sel ∧ valid d k = true

def method (api : API) (p : Plan) (code : Program) (entry : ABI.Entry) (e : Frame) (s m : Store) :=
  match (api.zip p.ms).find? (fun i => i.1.1.signature == entry.signature) with
  | some (_,k) => body code e s m k.guardPC k.body 512
  | none => .unsupported

-- Begin at PC 0. Only receive has the empty initial stack at its body.
def execute (im : Image) (p : Plan) (code : Program) (e : Frame) (s m : Store) :=
  match Dispatch.run im e.d 4 0 [] with
  | .revert => Result.revert
  | .enter pc [] => run code e 512 ((Dispatch.fetch code.blocks (pc-1)).drop 1) [] m s []
  | .enter pc [sig] =>
    match p.ms.find? (fun (k : Method) => pc == k.body) with
    | none => Result.unsupported
    | some k => run code e 512 ((Dispatch.fetch code.blocks k.guardPC).drop (pc-k.guardPC)) [sig] m s []
  | _ => Result.unsupported

private theorem lookup {xs : List Method} {k : Method} (f : Method → Nat)
    (h : (xs.map f).Nodup) (hk : k ∈ xs) (n : Nat) (eq : n = f k) :
    xs.find? (fun i => n == f i) = some k := by
  subst n
  induction xs with
  | nil => cases hk
  | cons a as ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp hk with rfl|h'
    · simp
    · have ne : f k ≠ f a := fun e => h.1 (e ▸ List.mem_map_of_mem (f := f) h')
      have bad : (f k == f a) = false := by simp [ne]
      simp [List.find?,bad,ih h.2 h']

theorem chain {im : Image} {p : Plan} (cert : Dispatch.Certified im p) {api : API}
    {e : Frame} {entry : ABI.Entry} (h : selected api p entry e.d) (code : Program) (s m : Store) :
    execute im p code e s m = method api p code entry e s m := by
  obtain ⟨args,k,hk,sel,ok⟩ := h
  have mem := (List.of_mem_zip (List.mem_of_find?_eq_some hk)).2
  have head : bySelector p.ms e.d = .enter k.body [e.d.sig] := by
    unfold bySelector
    simp [lookup _ cert.unique mem _ sel, ok]
  have nonempty : e.d.size ≠ 0 := by
    have le := (Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _).mp ok).1).2
    have := of_decide_eq_true le
    omega
  have gate : Dispatch.run im e.d 4 0 [] = .enter k.body [e.d.sig] := by
    rw [Dispatch.correct cert]
    cases hr : p.recv <;> simp [Dispatch.spec,nonempty,head]
  unfold execute method
  rw [gate,hk]
  simp [lookup _ cert.bodies mem (k.body) rfl,body]

theorem entryV1 {a : ABI.Entry} {e : Frame} (s m : Store)
    (h : selected Dispatch.uniswap.api.methods Dispatch.uniswap.plan a e.d) :
    execute Dispatch.uniswap.im Dispatch.uniswap.plan V1.code e s m = V1.invoke a e s m :=
  chain Dispatch.uniswap.certified h _ _ _

theorem entryPool {a : ABI.Entry} {e : Frame} (s m : Store)
    (h : selected Dispatch.curve.api.methods Dispatch.curve.plan a e.d) :
    execute Dispatch.curve.im Dispatch.curve.plan Pool.code e s m = Pool.invoke a e s m :=
  chain Dispatch.curve.certified h _ _ _

theorem emptyV1 (e : Frame) (s m : Store) (h : e.d.size = 0) :
    execute Dispatch.uniswap.im Dispatch.uniswap.plan V1.code e s m =
    run V1.code e 512 ((Dispatch.fetch V1.code.blocks 835).drop 1) [] m s [] := by
  unfold execute
  rw [Dispatch.correct Dispatch.uniswap.certified]
  have eq : Dispatch.spec Dispatch.uniswap.plan.ms Dispatch.uniswap.plan.recv e.d = .enter 836 [] := by
    change (if e.d.size = 0 then Dispatch.Result.enter 836 [] else bySelector _ e.d) = _
    simp [h]
  rw [eq]
#print axioms entryV1
#print axioms entryPool
end AMM
