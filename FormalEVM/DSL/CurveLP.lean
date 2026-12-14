import FormalEVM.DSL.Bounded
import FormalEVM.DSL.LP

/- This declaration is the closed target of source translation. The wire
   interface comes from program.abi and program.constructor.abi. -/
namespace FormalEVM.DSL.CurveLP

def title : Bounded.Field := ⟨"tokenName",64⟩
def ticker : Bounded.Field := ⟨"tokenSymbol",32⟩
def owner : Signature := ⟨"owner",[],.address,.view⟩
def imports : List (String × Interface) := [("PoolOwner",{functions := [owner]})]
def labels := title.assign 0 ++ ticker.assign 3

def boot : Bounded.Action :=
  let n := Expr.mul (.arg 6) (.arg 7)
  {method := {name := "constructor",inputs := List.replicate 8 .uint,
              output := .unit,mutability := .nonpayable,
              body := [⟨[],.require (.lt n (.lit (2^256))) none⟩,⟨[],.check .sender⟩] ++ labels ++
                [⟨[],.write (.scalar "precision") (.assign (.arg 5))⟩,
                 ⟨[],.write (.scalar "issuer") (.assign .sender)⟩,
                 ⟨[],.write (.field "units" .sender) (.assign n)⟩,
                 ⟨[],.write (.scalar "shares") (.assign n)⟩,
                 LP.log "Transfer" (.addr 0) .sender n]},
   params := [.text 64,.text 32,.scalar,.scalar],exponent := some 5}

def rename : Bounded.Action :=
  {method := {name := "set_name",inputs := List.replicate 5 .uint, output := .unit,
              mutability := .nonpayable,
              body := [⟨[],.call ⟨.scalar "issuer",owner,[],.abi,.closed⟩⟩,
                ⟨[],.require (.eq (.response 0) .sender) none⟩] ++ labels},
   params := [.text 64,.text 32]}

def onlyIssuer : Rule := ⟨[],.require (.eq .sender (.scalar "issuer")) none⟩

def reassign : Method :=
  {name := "set_minter",inputs := [.address],output := .unit,mutability := .nonpayable,
   body := [onlyIssuer,⟨[],.write (.scalar "issuer") (.assign (.arg 0))⟩]}

def issue (increase : Bool) : Method :=
  let n := Expr.arg 1
  let units := Expr.field "units" (.arg 0)
  let shares := Expr.scalar "shares"
  let op := if increase then Change.credit n else Change.debit n
  let safe := if increase then Expr.lt (.add shares n) (.lit (2^256)) else Expr.le n units
  let log := if increase then LP.log "Transfer" (.addr 0) (.arg 0) n
    else LP.log "Transfer" (.arg 0) (.addr 0) n
  {name := if increase then "mint" else "burnFrom",inputs := [.address,.uint],
   output := .bool,mutability := .nonpayable,
   body := [onlyIssuer,⟨[],.require (.ne (.arg 0) (.addr 0)) none⟩,⟨[],.require safe none⟩,
      ⟨[],.write units op⟩,⟨[],.write shares op⟩,log],result := .boolean true}

def approve : Method :=
  let k := Expr.relation "limit" .sender (.arg 0)
  {LP.approveMethod with body := [⟨[],.check .sender⟩,
    ⟨[.ne (.arg 1) (.lit 0)],.require (.eq k (.lit 0)) none⟩,
    ⟨[],.write k (.assign (.arg 1))⟩,LP.log "Approval" .sender (.arg 0) (.arg 1)]}

def delegated : Method :=
  let k := Expr.relation "limit" (.arg 0) .sender
  let guards : List Expr := [.ne .sender (.scalar "issuer"),.ne k (.sub (.lit (2^256)) (.lit 1))]
  {LP.transferFromMethod with body := LP.movement (.arg 0) (.arg 1) (.arg 2) ++
    [⟨guards,.require (.le (.arg 2) k) none⟩,⟨guards,.write k (.debit (.arg 2))⟩,
     LP.log "Transfer" (.arg 0) (.arg 1) (.arg 2)]}

def base : Contract :=
  {LP.contract with
   name := "CurveLP",addresses := ["issuer"],
   scalars := title.keys ++ ticker.keys ++ ["precision","shares"],
   methods := [LP.read "decimals" [] (.scalar "precision"),
      {name := "minter",inputs := [],output := .address,mutability := .view,result := .scalar "issuer"},
      LP.read "totalSupply" [] (.scalar "shares"),
      LP.read "balanceOf" [.address] (.field "units" (.arg 0)),
      LP.read "allowance" [.address,.address] (.relation "limit" (.arg 0) (.arg 1)),
      reassign,issue true,issue false,LP.transferMethod,approve,delegated]}

def program : Bounded.Program :=
  ⟨base,[title,ticker],boot,[("name",title),("symbol",ticker)],[rename]⟩

def contract := program.runtime
def minter (s : State) := s (.scalar "issuer")
def precision (s : State) := s (.scalar "precision")

set_option maxRecDepth 12000
theorem valid : contract.valid = true := by decide +kernel
theorem boot_valid : program.creation.valid = true := by decide +kernel

theorem invariant_iff {s : State} :
    contract.invariant s ↔ minter s < 2^160 ∧ LP.contract.invariant s := by
  simp [contract,program,Bounded.Program.runtime,base,Contract.invariant,LP.contract,Ty.fits,minter]

theorem boot_invariant {s : State} : program.creation.invariant s ↔ contract.invariant s := Iff.rfl

end FormalEVM.DSL.CurveLP
