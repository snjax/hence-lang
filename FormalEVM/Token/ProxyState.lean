import FormalEVM.Token.Boot
import FormalEVM.Proof.Account.Proxy.Certified

namespace FormalEVM.Token.Fixed.Proxy
open World World.Execution Proof.Account.Proxy

def active (a b : Version) (z : Snapshot) := if z.active then b else a

structure Ready (d : Config) (target : Address) (a b : Version) (keys : Scope)
    (j : State) (z : Snapshot) : Prop where
  wide : d.wide = true
  proxy : j.ledger.code target = d.runtime
  first : j.ledger.code d.first = a.runtime
  second : j.ledger.code d.second = b.runtime
  native : Calls.precompile target = false
  native1 : Calls.precompile d.first = false
  native2 : Calls.precompile d.second = false
  stored : Stored (active a b z) keys tag z.active.toNat (project j target) z.book

end FormalEVM.Token.Fixed.Proxy
