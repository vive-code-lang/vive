import Vive.Analysis.NameIndex
import Vive.Core.IR.Declarations

namespace Vive.Core.HostOwned

structure Grant where
  declaration : String
  origin : String
  binding : HostOwnedBinding

def validBinding (b : HostOwnedBinding) : Bool :=
  !b.typeIdentity.isEmpty && b.size > 0 && b.alignment > 0 &&
    b.alignment &&& (b.alignment - 1) == 0 && b.size % b.alignment == 0 &&
    Foreign.isCSymbol b.dropSymbol

def Grant.check (g : Grant) (declaration : Option Record) : Result Unit := do
  let some r := declaration | throw s!"unknown opaque declaration '{g.declaration}'"
  unless r.isHostOwned && !r.isResource && r.origin == g.origin do
    throw s!"'{g.declaration}': host grant requires its exact opaque declaring module"
  unless validBinding g.binding do
    throw s!"'{g.declaration}': invalid nonzero Rust geometry or destructor symbol"

/-- Check unique grants in request order, then attach them in declaration
    order. Only the opaque type's declaring module can receive drop authority. -/
def bind (p : Program) (grants : List Grant) : Result Program := do
  match grants with
  | [] => return p
  | [g] =>
    g.check (p.records.find? (·.name == g.declaration))
    let records := p.records.map fun r =>
      if g.declaration == r.name then { r with hostBinding := some g.binding } else r
    return { p with records }
  | _ :: _ :: _ =>
    let .ok bindings := Analysis.NameIndex.checked "opaque host grant" Grant.declaration grants
      | throw "duplicate opaque host grant"
    let check := fun (lookup : String → Option Record) =>
      grants.forM fun g => g.check (lookup g.declaration)
    -- Branch outside the traversal so compiled lookups share one index.
    let validation := if grants.length ≤ 4 then check (fun name => p.records.find? (·.name == name))
      else check (Analysis.NameIndex.first Record.name p.records).get
    validation
    let records := p.records.map fun r =>
      (bindings.get r.name).elim r fun g => { r with hostBinding := some g.binding }
    return { p with records }

def bindMetadata (source : String) (p : Program)
    (declaration : String → String → String := fun _ name => name) : Result Program := do
  let mut result : Array Grant := #[]
  for line in source.splitOn "\n" do
    let words := (line.split Char.isWhitespace).filter (· != "")
    if words.isEmpty then continue
    let [name, origin, rustType, size, alignment, dropSymbol] := words
      | throw "host metadata requires NAME ORIGIN RUST_TYPE SIZE ALIGNMENT DROP_SYMBOL"
    let some size := size.toNat? | throw "invalid Rust size"
    let some alignment := alignment.toNat? | throw "invalid Rust alignment"
    result := result.push ⟨declaration origin name, origin, ⟨rustType, size, alignment, dropSymbol⟩⟩
  bind p result.toList

/-- Entry rejection has not run a worker and retains all incoming owners. -/
inductive EntryStatus where
  | noTransfer | workerErr | workerOk
  deriving BEq, Repr

def EntryStatus.code : EntryStatus → Nat
  | .noTransfer => 0 | .workerErr => 1 | .workerOk => 2

end Vive.Core.HostOwned
