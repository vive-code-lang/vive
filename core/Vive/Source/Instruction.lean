-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Core.Check
/-- Source edges remain symbolic while elaboration inserts operations. -/
inductive Continuation where
  | next | propagate | otherwise (no : String)
  | target (both : String) | branch (yes no : String)
  deriving Repr, Inhabited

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

/-- The explicit marker disambiguates both an empty operand list and
    a list whose first place is itself named `with`. -/
def Call.operandWords : Option (List String) → List String
  | none => []
  | some [] => ["with","-"]
  | some args@("with" :: _) => "with" :: args
  | some args => args

def Call.words (c : Call) := Call.operandWords c.operands ++ c.grants

/-- A call before physical places are numbered. Names retain the lexical
    identity chosen by the caller and exits stay symbolic through insertion. -/
structure Invocation where
  target : String
  binding : Call
  edge : Core.Check.Continuation
  deriving Repr, Inhabited

inductive CallMode where
  | ordinary | isolated | tail | permit (body : String)
  deriving Repr, Inhabited

def CallMode.word : CallMode → String
  | .ordinary => "call"
  | .isolated => "call.isolated"
  | .tail => "tail"
  | .permit body => "call.permit[" ++ body ++ "]"

def CallMode.parse? : String → Option CallMode
  | "call" => some .ordinary
  | "call.isolated" => some .isolated
  | "tail" => some .tail
  | op =>
    if op.startsWith "call.permit[" && op.endsWith "]" then some (.permit ((op.drop 12).dropRight 1))
    else none

/-- A physical call after substituting named frame members. The
    original optional marker and edge stay separate from the expanded
    operand names, which may themselves spell source keywords. -/
structure SuppliedCall where
  label : Option String
  mode : CallMode
  target : String
  marked : Bool
  args : List String
  suffix : List String
  deriving Repr, Inhabited

def SuppliedCall.words (c : SuppliedCall) :=
  let args := if c.marked then "with" :: c.args else c.args
  (c.label.map (· ++ ":")).toList ++ c.mode.word :: c.target :: (args ++ c.suffix)

def SuppliedCall.inputs (c : SuppliedCall) := "with" :: c.args

inductive Instruction where
  | text (tokens : List String)
  | invoke (call : Invocation)
  | supplied (call : SuppliedCall)
  deriving Repr, Inhabited

def Instruction.words : Instruction → List String
  | .text tokens => tokens
  | .invoke c => "call" :: c.target :: (c.binding.words ++ c.edge.words)
  | .supplied c => c.words

def Instruction.unmarked (body : List String) : Instruction → Instruction
  | .supplied c => .supplied {c with label := none}
  | _ => .text body

def Instruction.asCall (target : String) (args : List String) (suffix : List String) : Instruction → Instruction
  | .supplied c => .supplied {c with label := none, mode := .ordinary, target, suffix := c.suffix ++ suffix}
  | _ => .text ("call" :: target :: (args ++ suffix))

def Instruction.before (args : List String) : Instruction → List String
  | .supplied c => c.inputs
  | _ => args.takeWhile (fun w => !["->","else","?"].contains w)

instance : Coe (List String) Instruction := ⟨.text⟩

end Vive.Source
