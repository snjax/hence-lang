import FormalEVM.IR.Auto.Batch.AccountWrites

/-! Fresh deployment of a local Fixed book. A finite list cannot enumerate
all address-indexed cells. An empty overlay is exact for an all-zero book,
and `Timed.Verified` checks the complete caller-supplied creation image. -/
namespace FormalEVM.IR.Auto.Batch.Accounts
open EVM DSL.Fixed World.Execution

variable {σ : Type} {ctor : Constructor σ} {cols : Columns σ}
    {init rt : Bytes} {ds : List (Endpoint σ)} {r : Creation.Request}

def fresh : Timed.Plan :=
  { types := [], nonzero := [], delay := 0, slot := 0, writes := [], timed := false }

def EmptyBook (cols : Columns σ) (a : σ) :=
  cols.total a = 0 ∧ (cols.balance a, cols.limits a) = ((fun _ => 0), (fun _ _ => 0))

def Methods (cols : Columns σ) (rt : Bytes) (ds : List (Endpoint σ))
    (pre : σ → Storage.State → Prop := Ready cols) :=
  if ds.all (fun d => d.header.view && !pairView d) then Certified cols rt ds else Runtime cols rt ds pre

structure Package (cols : Columns σ) (init rt : Bytes) (ctor : Constructor σ)
    (ds : List (Endpoint σ)) (pre : σ → Storage.State → Prop := Ready cols) : Prop where
  creation : Timed.Verified init rt fresh ctor (fun _ => []) (EmptyBook cols)
  runtime : Methods cols rt ds pre

variable {pre : σ → Storage.State → Prop}

/-- Check that the actual constructor, for every sender, timestamp and
address, accepts zero arguments and returns an entirely empty book. -/
theorem deliver (code : Timed.checked init rt fresh = true) (size : init.length ≤ 49152)
    (args : ctor.inputs = [])
    (zero : ∀ r, ∃ a, Timed.invoke ctor r [] = .done a ∧ EmptyBook cols a)
    (methods : Methods cols rt ds pre) : Package cols init rt ctor ds pre := by
  refine ⟨⟨code,size,by rw [args]; rfl,?_⟩,methods⟩
  intro r xs len
  have adm : Timed.admits fresh r [] = true := decide_eq_true r.now.isLt
  obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero len
  rw [ite_eq_left adm]
  obtain ⟨a,ok,h⟩ := zero r
  rw [ok]
  exact Timed.succeedEncoded rfl rfl (by simp) h

/-- Exact receipts for arbitrary suffixes, access lists, endowments and budgets. -/
theorem Package.receipt (cert : Package cols init rt ctor ds pre) (data : Bytes)
    (r : Creation.Request) :
    Creation.run (init ++ data) r = Timed.receipt init rt fresh data r :=
  Timed.run cert.creation.bytes data r

theorem Package.progress (cert : Package cols init rt ctor ds pre) (noValue : r.value = 0)
    (enough : Timed.required init rt fresh [] r ≤ r.gas) :
    Creation.run init r =
      .created rt (Timed.start r) (Timed.required init rt fresh [] r) := by
  have h := cert.creation.link r [] rfl
  have adm : Timed.admits fresh r [] = true := decide_eq_true r.now.isLt
  rw [ite_eq_left adm] at h
  obtain ⟨_,ok,_⟩ := h
  have blank : Timed.state fresh r [] = Timed.start r := rfl
  simpa only [Batch.encode,List.flatMap_nil,List.append_nil,blank] using
    cert.creation.progress rfl ok noValue enough

/-- A successful creation always links to these exact runtime bytes. Open
a transaction on the actual deployment result, with arbitrary other accounts. -/
theorem Package.launch (cert : Package cols init rt ctor ds pre)
    {data code : Bytes} {s : Storage.State} {fee : Nat}
    (created : Creation.run (init ++ data) r = .created code s fee)
    (peers : World.Calls.Ledger World.Execution.Accounts) (op : Opening) :
    r.value = 0 ∧ data = [] ∧ code = rt ∧ Methods cols code ds pre ∧
    ∃ a, Timed.invoke ctor r [] = .done a ∧ EmptyBook cols a ∧
      s.current = (fun _ => 0) ∧ Coverage.Online r.addr code (Ready cols)
        (Creation.activate r.addr code s peers op) a := by
  obtain ⟨nv,len,rfl,a,ok,exactSlots,_,zero⟩ := cert.creation.deployed created
  obtain ⟨im,slots⟩ := Creation.activated (addr := r.addr) (code := code)
    (s := s) (peers := peers) (opening := op)
  have blank : s.current = fun _ => 0 := exactSlots
  refine ⟨nv,List.eq_nil_of_length_eq_zero len,rfl,cert.runtime,a,ok,zero,blank,im,?_⟩
  rw [blank] at slots
  have balances := congrArg Prod.fst zero.2
  dsimp only at balances
  exact ⟨by rw [slots,zero.1],fun k _ => by rw [slots,balances],
    by rw [zero.1]; decide, fun k _ => by rw [balances]; exact (by decide : 0 < 2^256)⟩

end FormalEVM.IR.Auto.Batch.Accounts
