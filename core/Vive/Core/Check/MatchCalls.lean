-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Arguments
import Vive.Core.Syntax.Variants
import Vive.Core.FieldProjection

namespace Vive.Core.Check

/-- The original local prefix and the generated results whose loan
    origins are resolved with the actual call operands. -/
structure MatchResults where
  originals? : Option (List Slot) := none
  names : Std.HashSet String := {}

def MatchResults.originals (r : MatchResults) (d : Proc) := r.originals?.getD d.locals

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
      let edge ← match suffix with
        | [] => pure ["?"]
        | ["else",label] => pure ["else",label]
        | _ => throw "expected 'else label' before the case list"
      let callee ← scope.resolveCall d.layoutSite (← nameArg spec).1
      let [result] := callee.args.filter fun s => callee.isFreshSuccessResult s &&
          (match s.ty with | .named n _ => (records.find? (·.name == n)).any (!·.cases.isEmpty) | _ => false)
        | throw "match call requires one fresh variant result"
      let formals := callee.args.filter (·.name != result.name)
      unless args.length == formals.length do throw s!"'{callee.name}' needs {formals.length} operands before its cases"
      let mut bindings := callee.params.zip (line.resolvedCall.getD [])
      if bindings.isEmpty && !callee.params.isEmpty then
        let frame := OperandScope.ofProc (ValueInputs.bodyScope out)
        for (f,token) in formals.zip args do
          let ty ← if let some (root,path) := FieldProjection.path? token then do
            let base ← frame.index root
            let (_,t) ← FieldProjection.resolve records d.layoutSite (frame.slot base).ty path
            pure (if f.ty matches .ref _ then .ref t else t)
          else if token.front.isDigit then pure Ty.word else do
            let (j,_) ← frame.callActual token 0
            pure (frame.slot j).ty
          bindings ← inferCallBinding callee.sourceName bindings f.ty ty
        let .named nominal ts := result.ty | throw "expected a nominal result"
        let some r := records.find? (·.name == nominal) | throw s!"unknown variant '{nominal}'"
        for arm in Syntax.Variants.alternatives arms do
          let (pattern,_) ← Vive.Source.splitClause "->" arm
          let tag :: names := pattern | throw "expected a named case"
          let some index := r.cases.findIdx? (·.1 == tag) | throw s!"unknown case '{tag}'"
          for ((field,_),target) in (r.caseFields ts index).zip names do
            if let .ok j := frame.index target then
              bindings ← inferCallBinding callee.sourceName bindings field.ty (frame.slot j).ty
        discard <| inferredCallTypes callee.sourceName callee.params bindings
      let actuals := callee.args.map fun s => if s.name == result.name then held else args[formals.findIdx (·.name == s.name)]!
      let actualOf := fun n => (formals.zip args).findSome? fun (s,a) => if s.name == n then some a else none
      let slot : Slot := {
        name := held, ty := result.ty.subst bindings, location := some line.location
        origins := result.origins.bind (·.mapM actualOf id) }
      let call := {line with content := ["call",spec] ++ actuals ++ edge}
      Syntax.Variants.matchValue records {out with locals := out.locals ++ [slot], body := out.body.push call} line held arms
  return ({out with labels := out.labels ++ d.labels.map fun (n,i) => (n,starts[i]!)},⟨some d.locals,results⟩)

end Vive.Core.Check
