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

inductive Instruction where
  | text (tokens : List String)
  | invoke (call : Invocation)
  deriving Repr, Inhabited

def Instruction.words : Instruction → List String
  | .text tokens => tokens
  | .invoke c => "call" :: c.target :: (c.binding.words ++ c.edge.words)

instance : Coe (List String) Instruction := ⟨.text⟩

end Vive.Source
