-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Guard

/-! Frame transfers for aggregates, scalars and borrowed places. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

def CanPack (records : List Record) (a : Facts) (src : List Nat) (ts : List Ty) :=
  src.length = ts.length ∧ ∀ p ∈ src.zip ts, a[p.1]!.fits (layout records p.2)

instance (records a src ts) : Decidable (CanPack records a src ts) := by
  unfold CanPack; infer_instance

def storedBasis (rs : List Record) (f : Fact) :=
  if f.kind.any (plain rs) then some [] else f.payload

def fieldSources (rs : List Record) (a : Facts) (fields : List Nat) :=
  Basis.collect (fun i => storedBasis rs a[i]!) fields

def unpack (records : List Record) (a : Facts) (fields : List Nat) (ts : List Ty)
    (basis : Option (List Basis)) :=
  (fields.zip ts).foldl (fun row (i,t) => row.set! i (Fact.relate basis (layout records t))) a

def aggregate (records : List Record) (a : Facts) (typed : Nat → Layout) : Op → Option Edges
  | .pack dst fields => do
    let .product ts := typed dst | none
    if CanPack records a fields ts then return {yes := (clear a fields).set! dst (Fact.relate (fieldSources records a fields) (.product ts))}
    none
  | .unpack src fields => do
    let some (.product ts) := a[src]!.kind | none
    if fields.length = ts.length then return {yes := unpack records (a.set! src .vacant) fields ts a[src]!.payload}
    none
  | .inject dst tag fields => do
    let .choice tags := typed dst | none
    let ts ← tags[tag.toUInt64.toNat]?
    if CanPack records a fields ts then return {yes := (clear a fields).set! dst (Fact.relate (fieldSources records a fields) (.choice tags))}
    none
  | .caseOf src tag fields false => do
    let some (.choice tags) := a[src]!.kind | none
    let ts ← tags[tag]?
    if fields.length = ts.length then return ⟨unpack records (a.set! src .vacant) fields ts a[src]!.payload,some a⟩
    none
  | _ => none

def selectFields (rs : List Record) : Layout → List Nat → Option Layout
  | shape, [] => some shape
  | .product ts, i::rest => ts[i]?.bind fun t => selectFields rs (layout rs t) rest
  | _, _ => none

def selected (rs : List Record) (a : Fact) (path : PlacePath) : Option Layout := do
  let k ← a.kind
  if path.indirect then
    let .reference t := k | none
    selectFields rs (layout rs t) path.fieldsRev.reverse
  else selectFields rs k path.fieldsRev.reverse

def elements (t : Ty) : Layout → Bool
  | .product ts => ts.all (· == t)
  | .buffer elem | .indexed elem | .cell elem | .slice elem | .cursor elem => elem == t
  | _ => false

def residentOf (rs : List Record) (a : Fact) (t : Ty) : Bool :=
  a.kind.any fun k => match k with
    | .reference u => elements t (layout rs u)
    | _ => elements t k

/-- A copy or projection inherits its source type. All other
    scalar opcodes determine their result carrier. -/
@[inline] def scalarLayout : ScalarInstr → Layout
  | .copy .. | .project .. => .value
  | .integer op .. => .integer op.dst
  | .toInt _ d _ => .integer d
  | .octetOfWord _ => .octet
  | .convert _ p _ | .fromBits p _ | .ofInt p .. | .neg p _ | .sqrt p _ | .binary p .. | .fma p .. => .fp p
  | .tag .. | .boolSet .. | .boolXor .. | .wordOfBool .. | .wordOfOctet .. | .bits .. => .word

/-- Copies retain the source, so they must never carry owned storage.
    A whole-slot copy also keeps its input origin. -/
def scalarPlace (rs : List Record) (a : Facts) : ScalarInstr → Fact
  | .copy i => a[i]!
  | .project i p => ((selected rs a[i]! p).map Fact.store).getD .unknown
  | op => .data (scalarLayout op)

def projection (rs : List Record) (a : Facts) (typed : Nat → Layout) : Op → Option Edges
  | .borrow dst src path => do
    let .reference ty := typed dst | none
    if selected rs a[src]! path = some (layout rs ty) then
      return {yes := a.set! dst (a[src]!.borrow (.reference ty))}
    none
  | .borrowCell dst src _ => do
    let .reference ty := typed dst | none
    if residentOf rs a[src]! ty then
      return ⟨a.set! dst (a[src]!.borrow (.reference ty)),some a⟩
    none
  | .scalar dst op =>
    if Ownership.disposable rs (scalarPlace rs a op) then
      some ⟨a.set! dst (scalarPlace rs a op), if ScalarInstr.canTakeFailure op then some a else none⟩
    else none
  | _ => none

def slices (rs : List Record) (a : Facts) (typed : Nat → Layout) : Op → Option Edges
  | .openSpan dst .. =>
    if disposable rs a[dst]! then some ⟨a.set! dst (.data .span),some a⟩ else none
  | .openSlice dst src .. => do
    let .slice t := typed dst | none
    if disposable rs a[dst]! ∧ residentOf rs a[src]! t then
      return ⟨a.set! dst (a[src]!.borrow (.slice t)),some a⟩
    none
  | _ => none

def borrowFields (src : Fact) (a : Facts) (ids : List Nat) (ts : List Ty) :=
  (ids.zip ts).foldl (fun row (i,t) => row.set! i (src.borrow (.reference t))) a

/-- Read one borrowed arm without expanding its siblings into a frame layout. -/
def borrowedPayload? (rs : List Record) (ty : Ty) (tag : Nat) : Option (List Ty) := do
  let .named name args := ty | none
  let r ← rs.find? (·.name == name)
  if r.isHostOwned then none
  else (r.cases[tag]?).map fun _ => (r.caseFields args tag).map (·.1.ty)

def variants (rs : List Record) (a : Facts) : Op → Option Edges
  | .caseOf src tag ids true => do
    let some (.reference ty) := a[src]!.kind | none
    let ts ← borrowedPayload? rs ty tag
    if ids.length = ts.length ∧ ids.Nodup ∧ ids.all (fun i => disposable rs a[i]!) then
      return ⟨borrowFields a[src]! a ids ts,some a⟩
    none
  | _ => none

end Vive.Core.Reference.FrameOccupancy.Composition
