import FormalEVM.Flash.GrantFunding

namespace FormalEVM.Flash.Demo
open World World.Execution
open DSL.Examples.Token (bal)
open GrantFunding (frame nextState Payment)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

def lender : Creation.Request := {creator := 42,gas := 157073}
def asset : Creation.Request := {creator := 42,gas := 231713}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
theorem separate : Token.separated (Creation.cells 42) = true := by decide +kernel

theorem funded : Grant.Funded lender asset :=
  ⟨by decide,separate,by decide,by decide⟩

def keys := Creation.scope 42

def initial := Grant.book asset
def supplied := nextState initial 42 256 100
def prepared := nextState supplied 42 20 5

def openTx (f : Frame) : Invocation :=
  ⟨f,some {warm := fun a => a == f.sender || a == f.owner}⟩
def poolTx := openTx (frame 42 256 100)
def clientTx := openTx (frame 42 20 5)

structure Setup (r : Grant.Installed) (p c : Outcome) : Prop where
  deployed : Grant.Certificate lender asset 42 r
  pool : Payment keys (poolTx.enter r.world) initial 42 256 100 p
  borrower : Payment keys (clientTx.enter p.pending) supplied 42 20 5 c
  run : series [poolTx,clientTx] r.world = some ([p,c],c.pending)
  linked : Linked keys c.pending prepared

theorem setup : ∃ r p c, Setup r p c := by
  have layout := Creation.keys separate
  obtain ⟨r,cert⟩ := Grant.bootstrap funded 42 (by decide)
  have start : Linked keys (poolTx.enter r.world) initial :=
    cert.fields.opening {warm := fun a => a == (42 : Address) || a == (30 : Address)}
  obtain ⟨p,pool⟩ := GrantFunding.transfer (who := 42) (a := 256) (n := 100)
    start layout.move (by decide) (by decide) (by decide) (by decide +kernel)
  have after : Linked keys (clientTx.enter p.pending) supplied :=
    pool.link.opening {warm := fun a => a == (42 : Address) || a == (30 : Address)}
  obtain ⟨c,client⟩ := GrantFunding.transfer (who := 42) (a := 20) (n := 5)
    after layout.fund (by decide) (by decide) (by decide) (by decide +kernel)
  refine ⟨r,p,c,cert,pool,client,?_,client.link⟩
  have one : run (poolTx.enter r.world) poolTx.frame = some p := pool.run
  have two : run (clientTx.enter p.pending) clientTx.frame = some c := client.run
  simp [series,one,two]

theorem balances : prepared.token (bal 256) = 100 ∧ prepared.token (bal 20) = 5 ∧
    prepared.token Client.permit = 31 ∧ View.fees prepared.lender = 0 := by decide +kernel

end FormalEVM.Flash.Demo
