import Vive.Core.Instantiation
import Vive.Core.Keys.Kind

/-! Discover concrete instances and determine when their checked source bodies can be reused. -/
namespace Vive.Core.KeyLower

def concreteInstances (p : Checked) (entry : String) : Result (List ProcInstance) := do
  let root ← p.procedure entry
  unless root.decl.params.isEmpty do throw "execution requires a concrete entry procedure"
  p.reachableInstances entry

def keyOperand? : Instr → Option (Keys.Kind × Nat)
  | .step (.hashRef _ key) .. => some (.hashRef, key)
  | .step (.hash _ key) .. => some (.hash, key)
  | .step (.equal key _) .. => some (.equal, key)
  | .step (.compareKeys _ key _) .. => some (.compare, key)
  | .step (.relateRefs relation _ key _) .. => some (.ofRef relation, key)
  | _ => none

def sourceGraph? (p : Checked) (all : List ProcInstance) : Result (Option Checked) := do
  let mut reversed := []
  for inst in all do
    if !inst.types.isEmpty then return none
    let proc ← p.procedure inst.name
    let d := proc.decl
    if !p.methods.isEmpty && proc.code.any (fun
        | .step (.call name ..) .. => (p.methods.lookup name).isSome
        | _ => false) then return none
    if !d.params.isEmpty || d.byteMap.isSome || d.tabulate.isSome ||
        !d.valueInputs.isEmpty || proc.code.any (fun ins => (keyOperand? ins).isSome) then
      return none
    reversed := proc :: reversed
  let procs := reversed.reverse
  for proc in procs do
    unless ← proc.allReachable do return none
  return some {p with procs}

end Vive.Core.KeyLower
