import Vive.Core.KeyLower
import Vive.Core.Reference.Machine

/-! Execute checked table initializers for native emission. -/
namespace Vive.Core

/-- Read an initializer from the concrete source module used for this export. -/
abbrev TableReader := String → TableSpec → Result (Array UInt64)

open Reference Reference.Machine

/-- Materialize a checked unary initializer by executing its ordinary body for
    each index. Private initializers use their in-place word, not the host ABI. -/
def tabulateRow (p : Checked) (name : String) (count bits : Nat) : Result (Nat → Result UInt64) := do
  let root ← findProc p name
  let spec := root.decl.tabulate
  let source := ((spec.map (·.sourceName)).filter (!·.isEmpty)).getD name
  let loc := ((spec.map (·.location)).filter (!·.isEmpty)).getD root.decl.location
  let context := s!"{loc}: tabulate '{source}'"
  let validate := if spec.isSome then TableSpec.checkCount count else checkTableInitializer p root count
  validate.mapError fun message => s!"{context}: {message}"
  let p ← lowerKeys p name (keepConcrete := true)
  let proc ← findProc p name
  let start := frame proc #[none]
  let limit := 2 ^ min bits 64
  return fun i => do
    let result : Result UInt64 := do
      let f := { start with slots := start.slots.set! 0 (some (.word i.toUInt64)) }
      let (stop, _) ← exec p {} 100000 f [] {}
      match stop with
      | .fault message => throw message
      | .returned false _ => throw "initializer refused"
      | .returned true slots => readArg slots (.reg 0)
    let value ← result.mapError fun message => s!"{context}[{i}]: {message}"
    if value.toNat ≥ limit then
      throw s!"{context}[{i}]: value {value} does not fit in u{bits}"
    return value

def tabulateWords (p : Checked) (name : String) (count bits : Nat) : Result (Array UInt64) := do
  let row ← tabulateRow p name count bits
  let mut values := Array.emptyWithCapacity count
  for i in [:count] do values := values.push (← row i)
  return values

/-- One source batch retains these lazy values across its independently specialized roots. -/
structure PreparedTables where
  private mk ::
  private entries : Std.HashMap (String × String) (Option (Thunk (Option (Result (Array UInt64)))))

def PreparedTables.empty : PreparedTables := ⟨{}⟩

/-- On a checked leaf these steps cannot mention a specialized procedure name.
    Other operations run on slots and memory without access to the frame's name. -/
def TableSpec.nameIndependentStep : Instr → Bool
  | .fault | .step (.call ..) .. => false
  | .jump _ | .ret _ | .step _ .. => true

private def sharedTableResult (source : Checked) (name : String) (spec : TableSpec) :
    Option (Result (Array UInt64)) := do
  let program ← (source.reachable name).toOption
  let result := tabulateWords program name spec.count spec.width.bits
  if result.isOk then return result
  let proc ← program.findProc? name
  guard (!spec.sourceName.isEmpty && !spec.location.isEmpty && proc.code.all TableSpec.nameIndependentStep)
  return result

/-- A checked initializer is non-generic and its transitive calls take only words.
    Specializing it as its own root executes the same cloned instructions, including
    their fuel cost. Failures are shared only when the entire diagnostic is
    independent of the requesting root. -/
def PreparedTables.forExports (source : Checked) (shared : Bool) : PreparedTables := Id.run do
  unless shared do return .empty
  let mut entries := empty.entries
  for proc in source.procs do
    let some spec := proc.decl.tabulate | continue
    -- These two fields survive private renaming. Constructed declarations can
    -- reuse both, in which case neither initializer is shared.
    let key := (spec.location, spec.sourceName)
    if entries.contains key then
      entries := entries.insert key none
    else
      let values := Thunk.mk fun _ => sharedTableResult source proc.decl.name spec
      entries := entries.insert key (some values)
  return ⟨entries⟩

def PreparedTables.words (tables : PreparedTables) (p : Checked) (name : String) (spec : TableSpec) :
    Result (Array UInt64) := do
  if let some (some values) := tables.entries[(spec.location, spec.sourceName)]? then
    if let some result := values.get then return ← result
  -- Calls and explicit faults can name the caller's actual specialization.
  tabulateWords p name spec.count spec.width.bits

structure TableResults (α : Type) where
  private entries : Thunk (Std.HashMap (String × String) (Thunk (Option α)))

/-- Share a derived value only when the batch has a successful, unambiguous
    initializer. A missing result leaves the specialization's diagnostics intact. -/
def PreparedTables.mapSuccess (tables : PreparedTables) (f : Array UInt64 → α) : TableResults α :=
  ⟨Thunk.mk fun _ => tables.entries.filterMap fun _ entry => do
    let values ← entry
    return Thunk.mk fun _ => do
      let .ok words ← values.get | none
      return f words⟩

def TableResults.find? (results : TableResults α) (spec : TableSpec) : Option α :=
  results.entries.get[(spec.location,spec.sourceName)]?.bind fun cached => cached.get

end Vive.Core
