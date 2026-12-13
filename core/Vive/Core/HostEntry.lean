-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ExitMasks
import Vive.Analysis.NameIndex

/-! Public procedure admission shared by the reference machine and native bindings. -/
namespace Vive.Core

/-- A host can bind only the exposed, unbranded slots of a public procedure. -/
def Proc.checkHostEntry (d : Proc) (exposed : List Slot) : Result Unit := do
  if d.isPrivate then throw s!"'{d.name}': a private procedure cannot be a host entry"
  if exposed.any (·.brand.isSome) then
    throw s!"'{d.name}': host arguments and results must be raw slots; wrap the frame in a public procedure"

/-- The checked exits select results from vacant formal slots in declaration order. -/
def Proc.hostEntryResults (d : Proc) (borrowOwner := false) (objects := false) (byteSlices := false) : Result (List (Slot × Nat)) := do
  d.checkHostEntry d.args
  if d.args.any (fun a => !a.live && a.ty.isHostBorrow) then throw "borrowed host values cannot escape as results"
  unless d.params.isEmpty && d.args.all (fun a => a.ty.isScalar ||
      (objects && (a.ty.isWindow || (a.ty matches .array .. | .named .. | .ref _ | .slice _) ||
        (a.live && (a.ty matches .slots _ | .buf _)))) ||
      ((a.ty.isMemoryView || a.ty.isHostBorrow || (borrowOwner && a.ty == .owner) || (byteSlices && a.ty == .slice .bytes)) && a.live)) do
    throw "host entry requires concrete scalar results and scalar or borrowed inputs"
  return vacantParams d.args.zipIdx

/-- Index a wide exit once before testing the candidate results. Short results
    can consult the authored mask without allocating a table. -/
@[inline] def Proc.withHostExit (d : Proc) (ok : Bool) (width : Nat) (read : (Slot → Bool) → α) : α :=
  d.withExitMask ok width fun live =>
    read (fun s => live s.name)

theorem Proc.withHostExit_eq (d : Proc) (ok : Bool) (width : Nat) (read : (Slot → Bool) → α) :
    d.withHostExit ok width read = read (d.liveOnExit ok) := rfl

/-- The union has storage order. Each exit lists the values in caller order. -/
structure HostResults where
  fields : List (Slot × Nat)
  yes : List (Slot × Nat)
  no : List (Slot × Nat)

/-- A physical interface selects vacant places in formal order. For a
    logical call, the mask lists retained inputs followed by the authored
    payload. A returned take also needs publication if it arrived by value. -/
def Proc.hostResults (d : Proc) (vacant : List (Slot × Nat))
    (byValue : Ty → Bool := Ty.isScalar) : HostResults :=
  let taken := d.takenInputs?.getD []
  let candidates := if taken.isEmpty then vacant else
    Analysis.withMembers d.args.length taken fun move =>
      d.args.zipIdx.filter fun (s,_) => !s.live || (move s.name && byValue s.ty)
  d.withExitMasks candidates.length fun yes no =>
    let fields := candidates.filter fun (s,_) => yes s.name || no s.name
    if d.takenInputs?.isSome && !fields.tail.isEmpty then
      let named := Analysis.NameIndex.first (fun (s,_) => s.name) fields
      ⟨fields,d.yes.filterMap named.get,d.no.filterMap named.get⟩
    else ⟨fields,fields.filter (yes ·.1.name),fields.filter (no ·.1.name)⟩

/-- The C status ABI publishes results on success. -/
def Proc.hostSuccessResults (d : Proc) (objects := false) : Result (List (Slot × Nat)) := do
  let outputs ← d.hostEntryResults (objects := objects)
  d.withHostExit true outputs.length fun live => do
    for (output, _) in outputs do
      unless live output do throw s!"value entry result '{output.name}' must be live on success"
    return outputs

def Proc.hostEntryResult (d : Proc) : Result Nat := do
  let [(_, i)] ← d.hostSuccessResults | throw "value entry needs exactly one vacant word result"
  return i

def Proc.wordEntryResult (d : Proc) : Result Nat := do
  let result ← d.hostEntryResult
  unless d.args.all (·.ty == .word) do
    throw "value entry needs a non-generic procedure with only word arguments"
  return result

end Vive.Core
