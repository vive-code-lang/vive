-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Instruction
import Vive.Source.Delimited
import Vive.Analysis.Membership

namespace Vive.Core.Check

def Continuation.parse : List String → Except String Continuation
  | [] => pure .next
  | ["?"] => pure .propagate
  | ["else", no] => pure (.otherwise no)
  | ["->", both] => pure (.target both)
  | ["->", yes, no] => pure (.branch yes no)
  | _ => throw "expected '-> success failure' or 'else failure'"

end Vive.Core.Check

namespace Vive.Source

def CallMode.parse? : String → Option CallMode
  | "call" => some .ordinary
  | "call.isolated" => some .isolated
  | "tail" => some .tail
  | op =>
    if "call.permit[".isPrefixOf op && op.endsWith "]" then some (.permit ((op.drop 12).dropRight 1))
    else none

/-- Direct call modes share the same physical binding and callee
    type requirements. The body reader handles each mode's effects. -/
@[inline] def Call.direct (op : String) :=
  op == "call" || op == "tail" || op == "call.isolated" || "call.permit[".isPrefixOf op

/-- Separate grant selectors from physical places.
    The elements can be single words or grouped scalar result bindings. -/
@[inline] def Call.select {α : Type} [BEq α] (dash : α) (isGrant : α → Bool) (words : List α) :
    Option (List α) × List α :=
  let (grants, args) := words.partition isGrant
  let operands := if args.isEmpty then none else some (if args == [dash] then [] else args)
  (operands, grants)

def Call.parse (words : List String) : Call :=
  let (operands, grants) := select "-" (hasMarker · '@') words
  ⟨operands, grants⟩

/-- Each input can have one destination for its success writeback. -/
def Call.resultArguments (words : List String) : Except String (List (String × Option String)) :=
  read words []
where
  read : List String → List (String × Option String) → Except String (List (String × Option String))
    | [], acc => .ok acc.reverse
    | "=>" :: _, _ | [_, "=>"], _ => .error "expected a word on each side of '=>'"
    | src :: "=>" :: dst :: rest, acc =>
      if dst == "=>" then .error "expected a result word after '=>'"
      else read rest ((src, some dst) :: acc)
    | arg :: rest, acc => read rest ((arg, none) :: acc)

/-- Source names in callee slot order, before generating private
    places for scalar inputs with a writeback. -/
def Call.parseInputs (words : List String) : Except String Call := do
  unless words.contains "=>" do return parse words
  let args ← resultArguments words
  let isGrant := fun (src, dst?) => dst?.isNone && hasMarker src '@'
  let (operands, grants) := select ("-", none) isGrant args
  return ⟨operands.map (List.map Prod.fst), grants.map Prod.fst⟩

/-- A call's inputs end at the first continuation marker. -/
abbrev Call.argument (word : String) := word != "?" && word != "else" && word != "->"

/-- Textual instructions and generated calls enter the same elaborator.
    Malformed syntax stays located until the consumer requests a call. -/
def Instruction.call? : Instruction → Except String (Option Invocation)
  | .invoke c => return some c
  | .text ("call" :: target :: rest) => do
    let (args,suffix) := rest.span Call.argument
    return some ⟨target,Call.parse args,← Core.Check.Continuation.parse suffix⟩
  | _ => return none

/-- Result forwarding still needs the textual place-expansion step. -/
def Instruction.ofWords (words : List String) : Instruction :=
  if words.head? == some "call" && !words.contains "=>" then
    match (Instruction.text words).call? with
    | .ok (some invocation) => .invoke invocation
    | _ => .text words
  else .text words

/-- Grants alone infer the caller prefix. An explicit list with only
    grants must request zero storage positions. -/
def Call.given (args : List String) :=
  if args.all (hasMarker · '@') then "-" :: args else args

abbrev SuppliedCall.inputs (c : SuppliedCall) := Call.given c.args

def Instruction.unmarked (body : List String) : Instruction → Instruction
  | .supplied c => .supplied {c with label := none}
  | _ => .text body

def Instruction.asCall (target : String) (args : List String) (suffix : List String) : Instruction → Instruction
  | .supplied c => .supplied {c with label := none, mode := .ordinary, target, suffix := c.suffix ++ suffix}
  | _ => .text ("call" :: target :: (args ++ suffix))

def Instruction.before (args : List String) : Instruction → List String
  | .supplied c => c.inputs
  | _ => args.takeWhile Call.argument

/-- Build a prefix of caller formals only when the operands are implicit. -/
@[macro_inline] def Call.bind (call : Call) (name : String) (locals : List String) (arity : Nat) :
    Except String (List String) := do
  let args := call.operands.getD (locals.take arity)
  unless args.length == arity do throw s!"'{name}' expects {arity} arguments"
  return args

/-- The right worker gets the other formals in their original order. -/
def Call.remaining (formals selected : List String) :=
  Analysis.withMembers formals.length selected fun sent => formals.filter (!sent ·)

end Vive.Source
