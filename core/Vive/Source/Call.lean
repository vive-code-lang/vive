-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature
import Vive.Source.Instruction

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

def Call.parse (words : List String) : Call := Id.run do
  let explicit := words.head? == some "with"
  let tokens := if explicit then words.drop 1 else words
  let (grants, args) := tokens.partition (·.startsWith "@")
  let operands := if args.isEmpty && !explicit then none else some (if args == ["-"] then [] else args)
  return ⟨operands, grants⟩

/-- Textual instructions and generated calls enter the same elaborator.
    Malformed syntax stays located until the consumer requests a call. -/
def Instruction.call? : Instruction → Except String (Option Invocation)
  | .invoke c => return some c
  | .text ("call" :: target :: rest) => do
    let (args,suffix) := rest.span fun s => s != "?" && s != "else" && s != "->"
    return some ⟨target,Call.parse args,← Core.Check.Continuation.parse suffix⟩
  | _ => return none

/-- Result forwarding still needs the textual place-expansion step. -/
def Instruction.ofWords (words : List String) : Instruction :=
  if words.head? == some "call" && !words.contains "=>" then
    match (Instruction.text words).call? with
    | .ok (some invocation) => .invoke invocation
    | _ => .text words
  else .text words

def Call.bind (call : Call) (name : String) (locals : List String) (arity : Nat) :
    Except String (List String) := do
  let args := call.operands.getD (locals.take arity)
  unless args.length == arity do throw s!"'{name}' expects {arity} arguments"
  return args

end Vive.Source
