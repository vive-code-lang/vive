-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration.Inputs
import Vive.Core.Syntax.Variants
import Vive.Core.IR.CaseFields
import Vive.Core.TypeGrowth.Variables
import Vive.Core.TypeSyntax

namespace Vive.Core.Check

/-- The original local prefix and the generated results whose loan
    origins are resolved with the actual call operands. -/
structure MatchResults where
  originals? : Option (List Slot) := none
  names : Std.HashSet String := {}

def MatchResults.originals (r : MatchResults) (d : Proc) := r.originals?.getD d.locals

private structure VariantResult where
  slot : Slot
  variant : Record
  types : List Ty

private def variantResult? (records : List Record) (callee : Proc) (slot : Slot) : Option VariantResult := do
  guard (callee.isFreshSuccessResult slot)
  let .named n types := slot.ty | none
  let variant ← records.find? (·.name == n)
  guard (!variant.cases.isEmpty)
  return {slot,variant,types}

/-- Resolve the supplied operands exactly as for an ordinary call. Case
    payload destinations can determine any remaining type parameters. -/
private def matchBindings (records : List Record) (d callee : Proc) (result : VariantResult) (line : Line)
    (args arms : List String) (spelled : List Ty) : Result TypeBindings.Env := do
  let visible := ValueInputs.bodyScope d
  let initial := Elaboration.Builder.initial visible
  let frames := Elaboration.Frames.ofBody d (.fromNames visible initial.slots initial.positions) rfl
  let mut bindings := callee.params.zip spelled
  if callee.args.any (fun s => !TypeGrowth.isGround s.ty) then
    let (b,names) ← Elaboration.bindNames records frames callee line initial args
    let operands ← frames.operands b names
    bindings ← argumentBindings callee (frames.read b) (operands.map Elaboration.Operand.actual?) bindings
  for arm in Syntax.Variants.alternatives arms do
    let (pattern,_) ← Vive.Source.splitClause "->" arm
    let tag :: names := pattern | throw "expected a named case"
    let some index := result.variant.cases.findIdx? (·.1 == tag) | throw s!"unknown case '{tag}'"
    for ((field,_),target) in (result.variant.caseFields result.types index).zip names do
      if let .ok j := frames.scope.index target then
        bindings ← inferCallBinding callee.sourceName bindings field.ty (frames.scope.slot j).ty
  discard <| inferredCallTypes callee.sourceName callee.params bindings
  return bindings

/-- A result which is immediately matched belongs to the call expression. The
    caller can instead supply an ordinary slot to store the identical result. -/
def matchCalls (records : List Record) (scope : ProcedureScope) (d : Proc) : Result (Proc × MatchResults) := do
  unless d.body.any (fun l => l.words.head? == some "match call") do return (d,{})
  let mut out := {d with body := #[], labels := []}
  let mut starts := #[]
  let mut results : Std.HashSet String := {}
  for line in d.body do
    starts := starts.push out.body.size
    let "match call" :: spec :: rest := line.words | out := {out with body := out.body.push line}; continue
    let held := s!"result of match ({out.body.size})"
    results := results.insert held
    out ← problemAt line.location do
      let (inputs,arms) ← Vive.Source.splitClause "with" rest
      let (args,suffix) := inputs.span (· != "else")
      let args := args.map Syntax.Variants.matchSlot
      let edge ← match suffix with
        | [] => pure ["?"]
        | ["else",label] => pure ["else",label]
        | _ => throw "expected 'else label' before the case list"
      let (target,spelled) ← Elaboration.readTarget d.params line spec
      let callee ← scope.resolveAt d.layoutSite line.issuedIn target
      let [result] := callee.args.filterMap (variantResult? records callee)
        | throw "match call requires one fresh variant result"
      let position := callee.args.findIdx (·.name == result.slot.name)
      let formals := callee.args.eraseIdx position
      unless args.length == formals.length do throw s!"'{callee.name}' needs {formals.length} operands before its cases"
      let bindings ← if (callee.params.drop spelled.length).isEmpty then pure (callee.params.zip spelled)
        else matchBindings records out {callee with args := formals} result line args arms spelled
      let actuals := args.insertIdx position held
      let actualOf := fun n => (formals.zip args).findSome? fun (s,a) => if s.name == n then some a else none
      let slot : Slot := {
        name := held, ty := result.slot.ty.subst bindings, location := some line.location
        origins := result.slot.origins.bind (·.mapM actualOf id) }
      let call := {line with content := ["call",spec] ++ Vive.Source.Call.operandWords (some actuals) ++ edge}
      Syntax.Variants.matchValue records {out with locals := out.locals ++ [slot], body := out.body.push call} line held arms
  return ({out with labels := out.labels ++ d.labels.map fun (n,i) => (n,starts[i]!)},⟨some d.locals,results⟩)

end Vive.Core.Check
