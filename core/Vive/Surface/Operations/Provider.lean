-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.TypeTraversal
import Vive.Surface.Provider.Model
import Vive.Surface.Operations.Frame

namespace Vive.Surface.Operations

private def supportedTerm : Core.Ty → Bool
  | .word | .slice .word | .buf .word => true
  | .named name _ => Identifier.valid name
  | _ => false

/-- An operation forwards its one original word slice together with the opaque duties
    that name that exact slice. Host-owned or constructible types grant different authority. -/
def project (catalog : Provider.Catalog) (name : String) : Except String Signature := do
  let p ← (catalog.findProcedure name).mapError (fun why => s!"{name}: requires a checked public declaration ({why})")
  unless p.params.isEmpty && p.keyParams.isEmpty && p.orderParams.isEmpty && p.floatParam?.isNone do
    throw "generic or constrained operations need a separate profile"
  let names := p.formals.map (·.name)
  unless names.all Identifier.valid && (Std.HashSet.ofList names).size == names.length do
    throw "operation formal names must be unique identifiers"
  let [root] := p.formals.filter (fun f => f.ty == .slice .word)
    | throw "operation requires one exact retained word-slice root"
  unless root.entry && root.ok && root.err do throw "the exact root must remain live on both ordinary exits"
  let mut roles := #[]
  for f in p.formals do
    if f.ty.anyTerm (!supportedTerm ·) then throw "operation plans require closed word/view/buffer/nominal types"
    if f.loanFromAny?.isSome || f.pairedFrom?.isSome then throw "alternative or paired loans require a different profile"
    match f.ty with
    | .named n args =>
      let decl ← catalog.findNominal n
      if decl.hostOwned || decl.constructible || !decl.fields.isEmpty || decl.params.length != args.length ||
          decl.anchor != some (.slice .word) || decl.anchorView? != some (.slice .word) ||
          decl.pairedRoots?.isSome || decl.anchorField?.isSome then
        throw "operation requires an opaque ordinary direct-view nominal"
      unless f.loanFrom == some root.name do throw "operation nominal must depend on the exact retained root"
    | _ => if f.loanFrom.isSome then throw "only opaque operation positions carry dependencies"
    roles := roles.push ⟨f.name,f.ty.spelling,f.loanFrom,f.entry,f.ok,f.err⟩
  return ⟨p.name,root.name,roles⟩

end Vive.Surface.Operations
