import Hence.IR.Auto.ServicePeerCall
import Hence.IR.Auto.ServiceQuotes

namespace Hence.IR.Auto.ServicePeerPayment
open EVM

variable {c : Bytes} {paid : Nat} {left right : Site}

theorem certify {raw deps plan ts receiver hs rs routes query reply exit}
    (prices : ServiceQuotes.Certificate raw deps c plan ts receiver hs rs routes query reply exit)
    (ok : checks c (GatedBucket.rejectPC plan) paid left right = true) :
    Certificate c (GatedBucket.rejectPC plan) paid left right := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨valid,a⟩,b⟩ := ok
  refine ⟨GatedBucket.installed prices.decoded.admission.router.checked,valid,?_⟩
  intro m
  cases m
  · exact a
  · exact b

end Hence.IR.Auto.ServicePeerPayment
