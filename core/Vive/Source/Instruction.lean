-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Core.Check
/-- Source edges remain symbolic while elaboration inserts operations. -/
inductive Continuation where
  | next | propagate | otherwise (no : String)
  | target (both : String) | branch (yes no : String)
  deriving Repr, Inhabited

def Continuation.parse : List String → Except String Continuation
  | [] => pure .next
  | ["?"] => pure .propagate
  | ["else", no] => pure (.otherwise no)
  | ["->", both] => pure (.target both)
  | ["->", yes, no] => pure (.branch yes no)
  | _ => throw "expected '-> success failure' or 'else failure'"

def Continuation.words : Continuation → List String
  | .next => [] | .propagate => ["?"] | .otherwise no => ["else", no]
  | .target both => ["->", both] | .branch yes no => ["->", yes, no]

end Vive.Core.Check

namespace Vive.Source

/-- Operands select caller locations in callee order. Omitting the list
    selects the first formals. Capability grants are bound independently. -/
structure Call where
  operands : Option (List String)
  grants : List String
  deriving Repr, Inhabited

def Call.parse (words : List String) : Call := Id.run do
  let explicit := words.head? == some "with"
  let tokens := if explicit then words.drop 1 else words
  let (grants, args) := tokens.partition (·.startsWith "@")
  let operands := if args.isEmpty && !explicit then none else some (if args == ["-"] then [] else args)
  return ⟨operands, grants⟩

def Call.words (c : Call) :=
  (if c.operands == some [] then ["with","-"] else c.operands.getD []) ++ c.grants

/-- A call before physical places are numbered. Names retain the lexical
    identity chosen by the caller and exits stay symbolic through insertion. -/
structure Invocation where
  target : String
  binding : Call
  edge : Core.Check.Continuation
  deriving Repr, Inhabited

inductive Instruction where
  | text (tokens : List String)
  | invoke (call : Invocation)
  deriving Repr, Inhabited

def Instruction.words : Instruction → List String
  | .text tokens => tokens
  | .invoke c => "call" :: c.target :: (c.binding.words ++ c.edge.words)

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

instance : Coe (List String) Instruction := ⟨.text⟩

end Vive.Source
