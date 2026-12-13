-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Interface
import Vive.Core.Typing.Nominals.Terms
import Vive.Source.Exports.Labels

/-! Present checked identities in the scope selected by a file query.
    A type reached only through a signature keeps its defining identity. -/
namespace Vive.Core.Declarations

private def typeName (name : String → String) (t : Ty) : Ty :=
  match t with
  | .named n ts => .named (name n) (ts.map (typeName name))
  | .host (.record n) => .host (.record (name n))
  | .host (.slice (.record n)) => .host (.slice (.record (name n)))
  | .packedBytes w (.packet n) => .packedBytes w (.packet ((PackedName.ofDeclaration? (name n)).getD n))
  | .integer (.fixed n r) => .integer (.fixed (name n) r)
  | .integer (.interval n lo hi) => .integer (.interval (name n) lo hi)
  | .view w x => .view w (typeName name x)
  | .array n x => .array n (typeName name x)
  | .arrayPrefix n x => .arrayPrefix n (typeName name x)
  | .destinations x => .destinations (typeName name x)
  | .destination x => .destination (typeName name x)
  | .cell x => .cell (typeName name x)
  | .buf x => .buf (typeName name x)
  | .slots x => .slots (typeName name x)
  | .compact x => .compact (typeName name x)
  | .ref x => .ref (typeName name x)
  | .slice x => .slice (typeName name x)
  | other => other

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
  ts.flatMap fun ty => (Typing.Nominals.terms ty).filterMap fun
    | .named n _ | .host (.record n) | .host (.slice (.record n))
    | .integer (.interval n _ _) | .integer (.fixed n _) => some n
    | .packedBytes _ (.packet n) => some n.val
    | _ => none

def requirementTypes (u : Requirements.Use) : List Ty :=
  match u.reported with
  | .inr app => app.types
  | .inl (.property _ t) | .inl (.integerLimit t _) | .inl (.bytePlain t) => [t]
  | .inl (.binding a) | .inl (.workerSafe a) | .inl (.isolated a)
  | .inl (.restricted a _) | .inl (.sharedBank a _) => a.types
  | .inl (.disposeOnFault a t) => t :: a.types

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

def Interface.reachableTypes (i : Interface) (names : List String) (scope : TypeScope) :=
  typeClosure (typeEdges i.nominals) scope (names ++ i.procedures.flatMap Procedure.references)

/-- Expose the selected declarations and the shapes needed to read their
    signatures. An unrelated sibling in the same file adds no new type. -/
def Interface.nameTypes (i : Interface) (members : Source.FileExports) (scope : TypeScope) : Interface := Id.run do
  let protocols := members.protocols.fold (init := ({} : Source.Symbols)) fun out name methods =>
    methods.foldl (fun m label => m.insert (name ++ "_" ++ label) name) out
  if members.nominals.isEmpty && protocols.isEmpty && i.nominals.isEmpty && i.byteLayouts.isEmpty then return i
  let labels := members.nominals.labels
  let names := Source.preferredNames members.nominals
  let ty := typeName (fun key => names.getD key key)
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
