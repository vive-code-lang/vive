import Vive.Core.Instantiation.Reader
import Vive.Core.Keys.Kind

/-! Discover concrete instances and determine when their checked source bodies can be reused. -/
namespace Vive.Core.KeyLower

/-- Discovery, key selection and cloning can share any index that returns
    this checked program's first occurrence of each name. -/
abbrev SourceLookup (p : Checked) := {find : String → Result CheckedProc // find = p.procedure}

abbrev SourceLookup.indexed (p : Checked) : SourceLookup p := ⟨p.instanceReader.procedure,rfl⟩

theorem SourceLookup.eq_indexed (lookup : SourceLookup p) : lookup = .indexed p :=
  Subtype.ext lookup.property

/-- Ordinary and batched selection require the same concrete entry. -/
@[inline] def discover (find : String → Result CheckedProc)
    (visit : List ProcInstance → Result (List ProcInstance)) (entry : String) : Result (List ProcInstance) := do
  let root ← find entry
  unless root.decl.params.isEmpty do throw "execution requires a concrete entry procedure"
  visit [⟨entry,[]⟩]

@[inline] def concreteInstances (p : Checked) (entry : String) :=
  let reader := p.instanceReader
  discover reader.procedure reader.instancesFrom entry

@[inline] def keyOperand? : Instr → Option (Keys.Kind × Nat)
  | .step (.hashRef _ key) .. => some (.hashRef, key)
  | .step (.hash _ key) .. => some (.hash, key)
  | .step (.equal key _) .. => some (.equal, key)
  | .step (.compareKeys _ key _) .. => some (.compare, key)
  | .step (.relateRefs relation _ key _) .. => some (.ofRef relation, key)
  | _ => none

/-- Reuse requires resolving every key operation and method call.
    Reflexive equality needs a jump even without a key worker. -/
abbrev ordinaryCode (p : Checked) (proc : CheckedProc) : Bool :=
  !proc.code.any fun ins => (keyOperand? ins).isSome || match ins with
    | .step (.call n ..) .. => (p.methods.lookup n).isSome
    | _ => false

/-- Checked value inputs already have their private copy slots and entry copies. -/
def reusableBody (p : Checked) (proc : CheckedProc) : Bool :=
  let d := proc.decl
  d.params.isEmpty && d.callback.all (·.2.isEmpty) && d.byteMap.isNone && d.tabulate.isNone &&
    ordinaryCode p proc

/-- Stop at the first specialized instance or lookup error. Only after
    selecting all bodies in discovery order do we inspect their control flow. -/
def sourceBodies (find : String → Result CheckedProc) (reuse : CheckedProc → Bool) :
    List ProcInstance → List CheckedProc → Result (Option (List CheckedProc))
  | [],rev => .ok (some rev.reverse)
  | inst :: rest,rev => if !inst.types.isEmpty then .ok none else do
    let proc ← find inst.name
    if reuse proc then sourceBodies find reuse rest (proc :: rev) else .ok none

def sourceGraphWith (p : Checked) (find : String → Result CheckedProc)
    (reuse : CheckedProc → Bool) (all : List ProcInstance) : Result (Option Checked) := do
  let some procs ← sourceBodies find reuse all [] | return none
  if ← procs.allM CheckedProc.allReachable then return some {p with procs}
  return none

def sourceGraph? (p : Checked) := sourceGraphWith p p.instanceReader.procedure (reusableBody p)


end Vive.Core.KeyLower
