import Vive.Core.Instantiation.Reader
import Vive.Core.Keys.Kind

/-! Discover concrete instances and determine when their checked source bodies can be reused. -/
namespace Vive.Core.KeyLower

/-- Ordinary and batched selection require the same concrete entry. -/
@[inline] def discover (find : String → Result CheckedProc)
    (visit : List ProcInstance → Result (List ProcInstance)) (entry : String) : Result (List ProcInstance) := do
  let root ← find entry
  unless root.decl.params.isEmpty do throw "execution requires a concrete entry procedure"
  visit [⟨entry,[]⟩]

def concreteInstances (p : Checked) (entry : String) :=
  let reader := p.instanceReader
  discover reader.procedure reader.instancesFrom entry

@[inline] def keyOperand? : Instr → Option (Keys.Kind × Nat)
  | .step (.hashRef _ key) .. => some (.hashRef, key)
  | .step (.hash _ key) .. => some (.hash, key)
  | .step (.equal key _) .. => some (.equal, key)
  | .step (.compareKeys _ key _) .. => some (.compare, key)
  | .step (.relateRefs relation _ key _) .. => some (.ofRef relation, key)
  | _ => none

/-- Checked value inputs already have their private copy slots and entry copies. -/
def reusableBody (p : Checked) (proc : CheckedProc) : Bool :=
  let d := proc.decl
  d.params.isEmpty && d.callback.all (·.2.isEmpty) && d.byteMap.isNone && d.tabulate.isNone &&
    !proc.code.any fun ins => (keyOperand? ins).isSome || match ins with
      | .step (.call n ..) .. => (p.methods.lookup n).isSome
      | _ => false

def sourceGraphWith (p : Checked) (find : String → Result CheckedProc)
    (reuse : CheckedProc → Bool) (all : List ProcInstance) : Result (Option Checked) := do
  let mut reversed := []
  for inst in all do
    if !inst.types.isEmpty then return none
    let proc ← find inst.name
    unless reuse proc do return none
    reversed := proc :: reversed
  let procs := reversed.reverse
  for proc in procs do
    unless ← proc.allReachable do return none
  return some {p with procs}

def sourceGraph? (p : Checked) := sourceGraphWith p p.instanceReader.procedure (reusableBody p)


end Vive.Core.KeyLower
