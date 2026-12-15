-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.DeclarationOrder
import Vive.Core.Check.Names
import Vive.Core.Check.Parameters
import Vive.Core.Check.Type
import Vive.Core.IR.RecordIndex
import Vive.Core.Result.Location
import Vive.Core.Result.Attach
import Vive.Core.IR.CaseFields
import Vive.Core.ScopedRecords

/-! Record fields resolve in source order. Ordering retains the original
    rows and the checked name index for subsequent declaration checks. -/
namespace Vive.Core.Check

def checkCaseAnchor (find : String → Option Record) (r : Record) (t : Ty) : Result Unit := do
  if !r.cases.isEmpty then
    if let some roots := ScopedRecords.roots? find t then
      let .single root := roots | throw "a stored position needs each of its exact roots"
      unless some root == r.anchor do throw "a stored position must share the variant's exact root type"

def checkField (find : String → Option Record) (r : Record) (f : Field) : Result Unit := do
  completeType f.ty
  let role := r.pairedFields.any (fun (a,b) => f.name == a || f.name == b)
  let position := r.anchorField.isSome || role || ScopedRecords.sameRootField find r f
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
      checkCaseAnchor find r t
      validType find r.params (position || !r.cases.isEmpty) t
  else validType find r.params position f.ty

private def checkAttributes (find : String → Option Record) (r : Record) : Result Unit := do
  if r.isHostView && !r.params.isEmpty then throw "a host record has no type parameters"
  if r.isHostOwned && (r.isResource || !r.fields.isEmpty || !r.params.isEmpty) then
    throw s!"opaque host type '{r.name}' cannot have fields, parameters or a resource declaration"
  if let some root := r.anchor then
    unless r.isPrivate && !r.isResource && !r.isHostOwned do throw "an anchored record must be private"
    match root with
    | .slice elem => validType find r.params false elem
    | .bytes | .mutbytes | .packedBytes .. => pure ()
    | _ => validType find r.params false root

/-- Explain the refused roles only after scoped-root resolution fails. -/
private def pairFailure (find : String → Option Record) (r : Record) (left right : String) : String :=
  let rule := "a paired record requires two distinct fields with single scoped roots"
  let role (name : String) :=
    let path := s!"{r.name}.{name}"
    match r.fields.find? (·.name == name) with
    | none => some s!"Unknown field '{path}'"
    | some f => match ScopedRecords.root? find f.ty with
      | none => some s!"'{path}' has type '{f.ty.spelling}' with no single scoped root"
      | some root =>
        if root.byteCarrier == .mutbytes then some s!"'{path}' borrows mutable bytes and cannot be paired"
        else none
  let reasons := if left == right then [s!"'{r.name}.{left}' is named twice"]
    else [left,right].filterMap role
  String.intercalate ". " (rule :: reasons)

def checkProjections (find : String → Option Record) (r : Record) : Result Unit := do
  if let some via := r.anchorField then
    let [inner] := r.fields | throw s!"a scoped projection requires one nested position in '{r.name}'"
    unless r.readableFields.isEmpty do
      throw s!"a nested position cannot be exposed as a borrowed field ('{r.name}.{inner.name}')"
    let some (_, field) := ScopedRecords.projection? find r |
      throw s!"unknown or private scoped projection '{via}' in '{r.name}'"
    unless ScopedRecords.root? find inner.ty == some field.ty do
      throw s!"nested position must be scoped to the declared field type. '{r.name}.{inner.name}' needs an anchor of type '{field.ty.spelling}' for 'via {via}'"
  if let some (left,right) := r.pairedFields then
    unless r.isPrivate && !r.isResource && r.anchor.isNone && r.readableFields.isEmpty do
      throw s!"a paired position must be private with unexposed fields ('{r.name}')"
    unless (ScopedRecords.pair? find r (r.params.map Ty.var)).isSome do
      throw (pairFailure find r left right)
    unless r.cases.isEmpty do throw s!"only an ordinary record can pair position fields ('{r.name}')"

/-- The case table partitions the flattened fields into named payloads. -/
def checkCases (r : Record) : Result Unit := do
  if r.cases.isEmpty then return
  Identifier.distinct "case" (r.cases.map Prod.fst) (fun n => s!"{r.name}.{n}")
  let total := r.payloadCount
  unless total == r.fields.length do
    throw s!"variant '{r.name}' declares {total} payload fields but contains {r.fields.length}"

def checkRecord (find : String → Option Record) (r : Record) : Result Unit := do
  if reservedTypeName r.name then throw s!"reserved record name '{r.name}'"
  checkParams r.params
  checkAttributes find r
  Identifier.distinct "field" (r.fields.map (·.name)) (fun n => s!"{r.name}.{n}")
  atSource ((r.fields.head?.bind (·.location)).getD r.name) (checkProjections find r)
  checkCases r
  r.fields.forM fun f => atSource (f.location.getD s!"{r.name}.{f.name}") (checkField find r f)

/-- Facts retained by both source and concrete declaration checks. -/
structure CheckedRecords (source ordered : List Record) : Prop where
  distinct : (source.map Record.name).Nodup
  fields : source.forM (checkRecord (findDecl? source Record.name)) = .ok ()
  order : orderRecords source (findDecl? source Record.name) = .ok ordered

theorem CheckedRecords.perm (ok : CheckedRecords source ordered) : ordered.Perm source :=
  orderRecords_perm ok.order

def SameLookup (rs ts : List Record) := findDecl? rs Record.name = findDecl? ts Record.name

theorem CheckedRecords.lookup (scope : CheckedRecords source rs) : SameLookup source rs :=
  findDecl?_perm scope.perm.symm scope.distinct

structure RecordScope (source : List Record) where
  ordered : List Record
  index : RecordIndex source
  checked : CheckedRecords source ordered

def checkRecords (source : List Record) : Result (RecordScope source) := do
  let table ← Result.attach (Analysis.NameIndex.checked "record name" Record.name source)
  have facts := Analysis.NameIndex.checked_iff.mp table.property
  let index : RecordIndex source := ⟨table.val.get, by rw [←facts.2]; intro _; rfl⟩
  let fields ← Result.attach (source.forM (checkRecord index.val))
  let ordered ← Result.attach (orderRecords source index.val)
  return ⟨ordered.val, index,
    {distinct := facts.1, fields := index.lookup_eq ▸ fields.property, order := index.lookup_eq ▸ ordered.property}⟩

end Vive.Core.Check
