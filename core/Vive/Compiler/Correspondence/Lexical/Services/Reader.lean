-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Services.Body

/-! Bind a supplied protocol to the original retained value body. An
    automatic contract comes from declared source statements, resolved
    formal roles and type alternatives. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result)
namespace Services

structure Declarations where
  scope : Core.Program
  methods : Core.MethodTable

def Declarations.ofProgram (p : Core.Checked) : Declarations :=
  ⟨{records := p.records,procs := p.procs.map (·.decl)},p.methods⟩

def Declarations.script (d : Declarations) (key : String) : Result Frame.Script := do
  let some q := d.scope.procs.find? (·.name == key) | throw s!"missing declared provider '{key}'"
  Frame.scriptOf d.scope d.methods q q.origin

def provider (env : Declarations) (types : Surface.TypeEnv) (sig : Surface.FunctionType)
    (plan : Surface.Provider.CallPlan) (key : String) (loans : List Loan) : Result Scalar := do
  let script ← env.script key
  let (args,_) ← inputs types sig (some plan.inputs.toList) loans
  interpret script args (packed types sig.result plan)

def supplied (f : Surface.Frontend) (env : Declarations) : Contracts := fun _ name loans => do
  let plan ← f.providers[name]?
  let sig ← f.checked.types.signatures[name]?
  (provider env f.checked.types sig plan plan.callee loans).toOption

def read (c : Catalog) (env : Declarations) (owner name : String) (loans : List Loan) : Result Scalar := do
  let .value s ← c.retained owner | throw "expected a value caller"
  let some ty := s.types.signatures[name]? | throw s!"missing signature for '{name}'"
  if let some plan := s.providers[name]? then
    let key := (s.resolve plan.callee).getD plan.callee
    return ← provider env s.types ty plan key loans
  let some key := s.names[name]? | throw s!"missing local procedure '{name}'"
  let .framed _ ← c.retained key | throw "expected a framed implementation"
  let (args,count) ← inputs s.types ty none loans
  let shape ← Shape.read s.types ty.result
  let ret := projected shape (List.range' count shape.width)
  interpret (← env.script key) args ret

def declared (c : Catalog) (env : Declarations) : Contracts := fun owner name loans =>
  (read c env owner name loans).toOption

end Services

end Vive.Compiler.Correspondence.Lexical
