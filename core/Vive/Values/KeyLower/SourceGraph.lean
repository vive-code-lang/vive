import Vive.Values.Instantiation
import Vive.Values.KeyProcedures

/-! Discover concrete instances and determine when their checked source bodies can be reused. -/
namespace Vive.Values.KeyLower

def procedure (p : Checked) (name : String) : Result CheckedProc :=
  (p.findProc? name).elim (.error s!"unknown procedure '{name}'") .ok

def instances (p : Checked) (entry : String) : Result (List ProcInstance) :=
  (ProcInstance.mk entry []).reachableFrom fun at_ => do
    let proc ← procedure p at_.name
    proc.calleesAt (proc.decl.params.zip at_.types)

def keyOperand? : Instr → Option (Keys.Kind × Nat)
  | .step (.hashRef _ key) .. => some (.hashRef, key)
  | .step (.hash _ key) .. => some (.hash, key)
  | .step (.equal key _) .. => some (.equal, key)
  | .step (.compareKeys _ key _) .. => some (.compare, key)
  | .step (.relateRefs relation _ key _) .. => some (.ofRef relation, key)
  | _ => none

def concreteInstances (p : Checked) (entry : String) : Result (List ProcInstance) := do
  let root ← procedure p entry
  unless root.decl.params.isEmpty do throw "execution requires a concrete entry procedure"
  instances p entry

def sourceGraph? (p : Checked) (all : List ProcInstance) : Result (Option Checked) := do
  let mut reversed := []
  for inst in all do
    if !inst.types.isEmpty then return none
    let proc ← procedure p inst.name
    let d := proc.decl
    if !d.params.isEmpty || d.byteMap.isSome || d.tabulate.isSome ||
        !d.valueInputs.isEmpty || proc.code.any (fun ins => (keyOperand? ins).isSome) then
      return none
    reversed := proc :: reversed
  let procs := reversed.reverse
  for proc in procs do
    unless ← proc.allReachable do return none
  return some {p with procs}

end Vive.Values.KeyLower
