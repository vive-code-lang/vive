-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.DeclarationOrder
import Vive.Core.Check.Parameters
import Vive.Core.Check.SlotType
import Vive.Core.Result.Attach
import Vive.Core.ScopedRecords

/-! Record fields resolve in source order. Ordering retains the original
    rows and the checked name index for subsequent declaration checks. -/
namespace Vive.Core.Check

def checkCaseAnchor (p : Program) (r : Record) (t : Ty) : Result Unit := do
  if !r.cases.isEmpty then
    if let some roots := t.scopedRoots? p.records then
      let .single root := roots | throw "a stored position needs each of its exact roots"
      unless some root == r.anchor do throw "a stored position must share the variant's exact root type"

def checkField (p : Program) (find : String → Result Record) (r : Record) (f : Field) : Result Unit := do
  completeType f.ty
  let role := r.pairedFields.any (fun (a,b) => f.name == a || f.name == b)
  let position := r.anchorField.isSome || role || r.sameRootField p.records f
  if r.isHostView then
    match f.ty with
    | .word | .boolean => pure ()
    | .host kind => checkHostKind find kind
    | _ => throw "host fields must refer to declared records, supported slices or scalars"
  else if r.anchor.isSome then
    match f.ty with
    | .bytes => pure ()
    | .ref t | .slice t => validType find r.params false t
    | t => do
      checkCaseAnchor p r t
      validType find r.params (position || !r.cases.isEmpty) t
  else validType find r.params position f.ty

private def checkAttributes (find : String → Result Record) (r : Record) : Result Unit := do
  if r.isHostView && !r.params.isEmpty then throw "a host record has no type parameters"
  if r.isHostOwned && (r.isResource || !r.fields.isEmpty || !r.params.isEmpty) then
    throw s!"opaque host type '{r.name}' cannot have fields, parameters or a resource declaration"
  if let some root := r.anchor then
    unless r.isPrivate && !r.isResource && !r.isHostOwned do throw "an anchored record must be private"
    match root with
    | .slice elem => validType find r.params false elem
    | .bytes | .mutbytes | .packedBytes .. => pure ()
    | _ => validType find r.params false root

def checkProjections (p : Program) (r : Record) : Result Unit := do
  if r.anchorField.isSome then
    let [inner] := r.fields | throw "a scoped projection requires one nested position"
    unless r.readableFields.isEmpty do throw "a nested position cannot be exposed as a borrowed field"
    let some (_, field) := r.rootProjection? p.records | throw "unknown or private scoped projection"
    unless inner.ty.scopeRoot? p.records == some field.ty do
      throw "nested position must be scoped to the declared field type"
  if r.pairedFields.isSome then
    unless r.isPrivate && !r.isResource && r.anchor.isNone && r.readableFields.isEmpty do
      throw "a paired position must be private with unexposed fields"
    unless (r.pairRoots? p.records (r.params.map Ty.var)).isSome do
      throw "a paired record requires two distinct fields with single scoped roots"
    unless r.cases.isEmpty do throw "only an ordinary record can pair position fields"

/-- The case table partitions the flattened fields into named payloads. -/
def checkCases (r : Record) : Result Unit := do
  if r.cases.isEmpty then return
  Identifier.distinct "case" (r.cases.map Prod.fst) (fun n => s!"{r.name}.{n}")
  let total := (r.cases.map Prod.snd).sum
  unless total == r.fields.length do
    throw s!"variant '{r.name}' declares {total} payload fields but contains {r.fields.length}"

def checkRecord (p : Program) (find : String → Result Record) (r : Record) : Result Unit := do
  if reservedTypeName r.name then throw s!"reserved record name '{r.name}'"
  checkParams r.params
  checkAttributes find r
  Identifier.distinct "field" (r.fields.map (·.name)) (fun n => s!"{r.name}.{n}")
  checkProjections p r
  checkCases r
  r.fields.forM fun f => atSource (f.location.getD s!"{r.name}.{f.name}") (checkField p find r f)

/-- Facts retained by both source and concrete declaration checks. -/
structure CheckedRecords (p : Program) (ordered : List Record) : Prop where
  distinct : (p.records.map Record.name).Nodup
  fields : p.records.forM (checkRecord p (findRecord p)) = .ok ()
  order : orderRecords p.records (findDecl? p.records Record.name) = .ok ordered

theorem CheckedRecords.perm (ok : CheckedRecords p ordered) : ordered.Perm p.records :=
  orderRecords_perm ok.order

structure RecordScope (p : Program) where
  ordered : List Record
  index : RecordIndex p.records
  checked : CheckedRecords p ordered

private theorem indexedRecord_eq {p : Program} (index : RecordIndex p.records) :
    indexedRecord index.val = findRecord p := by rw [index.lookup_eq]; rfl

/-- Share both readers across the procedure declarations in this scope. -/
def RecordScope.slotChecks (scope : RecordScope p) (objects : ObjectShape.Admissions p.records) : SlotChecks p :=
  ⟨⟨indexedRecord scope.index.val, indexedRecord_eq scope.index⟩,objects.validator⟩

def checkRecords (p : Program) : Result (RecordScope p) := do
  let table ← Result.attach (Analysis.NameIndex.checked "record name" Record.name p.records)
  have facts := Analysis.NameIndex.checked_iff.mp table.property
  let index : RecordIndex p.records := ⟨table.val.get, by rw [←facts.2]; intro _; rfl⟩
  let fields ← Result.attach (p.records.forM (checkRecord p (indexedRecord index.val)))
  let ordered ← Result.attach (orderRecords p.records index.val)
  return ⟨ordered.val, index,
    {distinct := facts.1, fields := indexedRecord_eq index ▸ fields.property, order := index.lookup_eq ▸ ordered.property}⟩

end Vive.Core.Check
