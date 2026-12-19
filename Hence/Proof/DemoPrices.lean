import Hence.Proof.Deployment
import Hence.Certificates.Add
import Hence.Certificates.Sub
import Hence.Certificates.Mul
import Hence.Certificates.Div

namespace Hence.Proof.Deployment
open Certificates
set_option maxRecDepth 12000

theorem add : Price Examples.Add Add.init Add.rt 53964 62607 :=
  derived Add.certified (by decide +kernel)

theorem sub : Price Examples.Sub Sub.init Sub.rt 53996 63039 :=
  derived Sub.certified (by decide +kernel)

theorem mul : Price Examples.Mul Mul.init Mul.rt 54078 64121 :=
  derived Mul.certified (by decide +kernel)

theorem div : Price Examples.Div Div.init Div.rt 53948 62391 :=
  derived Div.certified (by decide +kernel)

end Hence.Proof.Deployment
