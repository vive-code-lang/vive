-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Aliases
import Vive.Core.Check.Elaboration.Builder
import Vive.Core.Check.Arguments

/-! Ordinary calls and variant-result inference share the same source
    applications, literal and field bindings, and window coordinates. -/
namespace Vive.Core.Check.Elaboration

inductive Operand where
  | discard
  | place (name : String) (slot : Nat) (window : Option CallWindow)
  deriving Inhabited

def Operand.actual? : Operand → Option (Nat × Option CallWindow)
  | .discard => none | .place _ i w => some (i,w)

/-- Split off the final window before resolving its parent. An opening
    bracket inside quoted bytes belongs to the payload. -/
@[inline] def splitActual (token : String) : String × String :=
  if token.back != ']' then (token,"") else
    let pos := (token.revFind (· == '[')).getD token.endPos
    (token.extract 0 pos, token.extract pos token.endPos)

/-- A resolved target may use a private symbol outside the source grammar.
    Parse type arguments only for an unresolved application. -/
@[inline] def readTarget (params : List String) (line : Line) (spec : String) : Result (String × List Ty) :=
  match line.resolvedCall with
  | some [] => pure (spec,[])
  | some ts => pure (spec.takeWhile (· != '<'),ts)
  | none => do
    let (name,spellings) ← nameArg spec
    pure (name,← spellings.mapM (parseTy params))

/-- Bind literals and field places before reading any ordinal. This lets
    inference process all operands in one shared frame. -/
@[inline] def bindNames (records : List Record) (frames : Frames visible d) (callee : Proc) (line : Line)
    (b : Builder) (tokens : List String) : Result (Builder × Array (Option String)) := do
  let values := Std.HashSet.ofList callee.valueInputs
  let mut bound : Builder × Array (Option String) := (b,#[])
  for (token,formal) in tokens.zip callee.args do
    if token == "_" && !frames.scope.contains "_" then
      bound := (bound.1,bound.2.push none)
    else
      let (base,window) := splitActual token
      let (state,root) ← bound.1.literal d line base
      let (places,place) ← PlaceOperands.actual records d line state.toBuilder root (some formal)
        (values.contains formal.name) frames.declared
      bound := ({state with toBuilder := places},bound.2.push (some (place ++ window)))
  return bound

/-- Name and window lookup uses only the indexed slots. -/
@[inline] def Frames.actual (f : Frames visible d) (b : Builder) :=
  let scope := if b.slots.size == b.originalArity then f.scope
               else OperandScope.fromNames visible b.slots b.positions
  scope.callActual

@[inline] def Frames.operands (frames : Frames visible d) (b : Builder) (boundNames : Array (Option String)) :
    Result (List Operand) :=
  let actual := frames.actual b
  boundNames.toList.zipIdx.mapM fun (word,pos) => do
    let some n := word | return .discard
    let (i,w) ← actual n pos
    return .place n i w

end Vive.Core.Check.Elaboration
