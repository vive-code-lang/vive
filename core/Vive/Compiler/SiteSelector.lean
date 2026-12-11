-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

namespace Vive.Compiler

/-- A PC addresses the current graph. A line belongs to the selected
    worker's source and can identify several lowered instructions. -/
inductive SiteSelector where
  | pc (index : Nat)
  | line (location : String)

def SiteSelector.parse? (origin text : String) : Option SiteSelector := do
  if let some i := text.toNat? then return .pc i
  let ["line",n] := text.splitOn ":" | none
  let number ← n.toNat?
  return .line s!"{origin}:{number}"

def SiteSelector.pcs (sel : SiteSelector) (size : Nat) (lineAt : Nat → Option Core.Line) : List Nat :=
  match sel with
  | .pc i => if i < size then [i] else []
  | .line loc => (List.range size).filter fun i => (lineAt i).any (·.location == loc)

end Vive.Compiler
