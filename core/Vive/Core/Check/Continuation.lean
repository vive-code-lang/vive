-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR
import Vive.Core.SourceScope

namespace Vive.Core.Check

/-- Source edges remain symbolic while elaboration inserts operations. -/
inductive Continuation where
  | next | propagate | otherwise (no : String)
  | target (both : String) | branch (yes no : String)
  deriving Inhabited

def Continuation.parse : List String → Result Continuation
  | [] => pure .next
  | ["?"] => pure .propagate
  | ["else", no] => pure (.otherwise no)
  | ["->", both] => pure (.target both)
  | ["->", yes, no] => pure (.branch yes no)
  | _ => throw "expected '-> success failure' or 'else failure'"

def Continuation.words : Continuation → List String
  | .next => [] | .propagate => ["?"] | .otherwise no => ["else", no]
  | .target both => ["->", both] | .branch yes no => ["->", yes, no]

def Continuation.success? : Continuation → Option String
  | .target dest | .branch dest _ => some dest
  | _ => none

def Continuation.insertOnSuccess : Continuation → Continuation
  | .target dest | .branch _ dest => .otherwise dest
  | edge => edge

def Continuation.resolve (edge : Continuation) (op : Op) (label : String → Result Nat)
    (next : Result Nat) : Result Instr := do
  match edge with
  | .next =>
    if op.mayFail then throw "a fallible operation requires a failure edge"
    let n ← next; return .step op n n
  | .target dest =>
    unless op matches .call .. do throw "expected two continuations"
    let n ← label dest; return .step op n n
  | .branch yes no => return .step op (← label yes) (← label no)
  | .otherwise no =>
    if no == refusalLabel && !op.mayFail then throw "infallible operation cannot branch with '?'"
    return .step op (← next) (← label no)
  | .propagate =>
    unless op.mayFail do throw "infallible operation cannot branch with '?'"
    return .step op (← next) (← label refusalLabel)

end Vive.Core.Check
