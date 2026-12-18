-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Interface
import Vive.Core.IR.TypeNames
import Vive.Source.Exports.Labels

/-! Present checked identities in the scope selected by a file query.
    A type reached only through a signature keeps its defining identity. -/
namespace Vive.Core.Declarations

private def Procedure.nameTypes (p : Procedure) (ty : Ty → Ty) (protocols : Source.Symbols) : Procedure :=
  let app := fun (a : ProcInstance) => {a with types := a.types.map ty}
  let rows := fun (xs : List (List Ty)) => xs.map (·.map ty)
  {p with
    interfaceMember? := p.interfaceMember?.map fun m => {m with protocol := protocols.getD p.name m.protocol}
    formals := p.formals.map fun f => {f with ty := ty f.ty}
    methodBindings? := p.methodBindings?.map rows
    methodFamilies? := p.methodFamilies?.map rows
    methodReceiverBindings? := p.methodReceiverBindings?.map (·.map fun b => {b with receiver := ty b.receiver})
    defaultOverrides := rows p.defaultOverrides
    requirements := p.requirements.map (·.map ty app) }

private def Nominal.nameTypes (r : Nominal) (ty : Ty → Ty) : Nominal :=
  {r with
    fields := r.fields.map fun f => {f with ty := ty f.ty}
    alternatives := r.alternatives.map fun (n,ts) => (n,ts.map ty)
    anchor := r.anchor.map ty
    anchorView? := r.anchorView?.map ty
    pairedRoots? := r.pairedRoots?.map fun (a,b) => (ty a,ty b) }

/-- Identities occurring anywhere in a signature, including nominal arguments. -/
def typeReferences (ts : List Ty) : List String :=
  ts.flatMap fun ty => ty.collectTerms fun
    | .named n _ | .host (.record n) | .host (.slice (.record n))
    | .integer (.interval n _ _) | .integer (.fixed n _) => some n
    | .packedBytes _ (.packet n) => some n.val
    | _ => none

/-- Some requirements apply to one value, others to a selected call.
    Disposal on fault depends on both. -/
@[inline] def foldOperands (reported : Sum Requirements.Predicate ProcInstance)
    (call : ProcInstance → α) (value : Ty → α → α) (base : α) : α :=
  match reported with
  | .inr a => call a
  | .inl goal => match goal with
    | .property _ t | .integerLimit t _ | .bytePlain t => value t base
    | .binding a | .workerSafe a | .isolated a | .restricted a _ | .sharedBank a _ => call a
    | .disposeOnFault a t => value t (call a)

def requirementTypes (u : Requirements.Use) : List Ty :=
  foldOperands u.reported ProcInstance.types List.cons []

private def Procedure.references (p : Procedure) :=
  typeReferences <| p.formals.map (·.ty) ++ p.requirements.flatMap requirementTypes ++
    (p.methodBindings?.getD []).flatten ++ (p.methodFamilies?.getD []).flatten ++
    (p.methodReceiverBindings?.getD []).map (·.receiver) ++ p.defaultOverrides.flatten

def Nominal.references (r : Nominal) :=
  typeReferences <| r.fields.map (·.ty) ++ r.alternatives.flatMap Prod.snd ++
    r.anchor.toList ++ r.anchorView?.toList ++ r.pairedRoots?.toList.flatMap (fun (a,b) => [a,b])

def typeEdges (nominals : List Nominal) : Source.Reachable.Imports :=
  Std.HashMap.ofList (nominals.map fun n => (n.name, n.references))

/-- Follow checked alias bodies and accessible fields from the selected signature. -/
def typeClosure (edges : Source.Reachable.Imports) (scope : TypeScope) (names : List String) : Source.Reachable.Paths :=
  let aliases := names.filterMap fun key => (scope.alias? key).map Prod.snd
  Source.Reachable.visit edges {} (names ++ typeReferences aliases)

def Interface.reachableTypes (i : Interface) (names : List String) (scope : TypeScope)
    (edges : Source.Reachable.Imports := typeEdges i.nominals) :=
  typeClosure edges scope (names ++ i.procedures.flatMap Procedure.references)

/-- Expose the selected declarations and the shapes needed to read their
    signatures. An unrelated sibling in the same file adds no new type. -/
def Interface.nameTypes (i : Interface) (members : Source.FileExports) (scope : TypeScope) : Interface := Id.run do
  let protocols := members.protocols.fold (init := ({} : Source.Symbols)) fun out name methods =>
    methods.foldl (fun m label => m.insert (name ++ "_" ++ label) name) out
  if members.nominals.isEmpty && protocols.isEmpty && i.nominals.isEmpty && i.byteLayouts.isEmpty then return i
  let labels := members.nominals.labels
  let names := Source.preferredNames members.nominals
  let ty := Ty.mapNames (fun key => names.getD key key)
  let seen := i.reachableTypes names.keys scope
  let expose := fun key => if seen.contains key then
    match labels.spellings key with | [] => [key] | ns => ns
    else []
  let procedures := i.procedures.map (·.nameTypes ty protocols)
  let nominals := i.nominals.flatMap fun r =>
    let named := r.nameTypes ty
    (expose r.name).map fun name => {named with name}
  let layouts := i.byteLayouts.flatMap fun r => (expose r.name).map fun name => {r with name}
  return ⟨procedures,nominals,layouts⟩

end Vive.Core.Declarations
