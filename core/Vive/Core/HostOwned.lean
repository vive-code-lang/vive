import Vive.Core.IR.Declarations

namespace Vive.Core.HostOwned

structure Grant where
  declaration : String
  origin : String
  binding : HostOwnedBinding

/-- Only an explicit host grant for the declaring module attaches drop authority.
    A grant cannot turn a structural record or a resource into an opaque type. -/
def bind (p : Program) (grants : List Grant) : Result Program := do
  unless (grants.map (·.declaration)).eraseDups.length == grants.length do
    throw "duplicate opaque host grant"
  let mut records := p.records
  for grant in grants do
    let some record := records.find? (·.name == grant.declaration)
      | throw s!"unknown opaque declaration '{grant.declaration}'"
    unless record.isHostOwned && !record.isResource && record.origin == grant.origin do
      throw s!"'{grant.declaration}': host grant requires its exact opaque declaring module"
    let b := grant.binding
    unless !b.typeIdentity.isEmpty && b.size > 0 && b.alignment > 0 &&
        b.alignment &&& (b.alignment - 1) == 0 && b.size % b.alignment == 0 &&
        Foreign.isCSymbol b.dropSymbol do
      throw s!"'{grant.declaration}': invalid nonzero Rust geometry or destructor symbol"
    records := records.map fun r => if r.name == grant.declaration then { r with hostBinding := some b } else r
  return { p with records }

def bindMetadata (source : String) (p : Program) : Result Program := do
  let mut result : Array Grant := #[]
  for line in source.splitOn "\n" do
    let words := (line.split Char.isWhitespace).filter (· != "")
    if words.isEmpty then continue
    let [name, origin, rustType, size, alignment, dropSymbol] := words
      | throw "host metadata requires NAME ORIGIN RUST_TYPE SIZE ALIGNMENT DROP_SYMBOL"
    let some size := size.toNat? | throw "invalid Rust size"
    let some alignment := alignment.toNat? | throw "invalid Rust alignment"
    result := result.push ⟨name, origin, ⟨rustType, size, alignment, dropSymbol⟩⟩
  bind p result.toList

/-- Entry rejection has not run a worker and retains all incoming owners. -/
inductive EntryStatus where
  | noTransfer | workerErr | workerOk
  deriving BEq, Repr

def EntryStatus.code : EntryStatus → Nat
  | .noTransfer => 0 | .workerErr => 1 | .workerOk => 2

end Vive.Core.HostOwned
