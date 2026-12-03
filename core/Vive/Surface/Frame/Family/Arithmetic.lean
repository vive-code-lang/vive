-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Block
import Vive.Surface.Frame.Family.Template
import Vive.Surface.Frame.Substitution

/-! Determine the arithmetic mode inherited by declarations following
    a selected table. Search from the last emitted copy backwards. -/
namespace Vive.Surface.Frame

def arithmeticMode? (line : Substring) : Option Source.WordArithmetic :=
  if !FamilyDirective.starts line "arithmetic" then none else
    match Source.lineTokens line with
    | ["arithmetic", "checked"] => some .checked
    | ["arithmetic", "wrapping"] => some .wrapping
    | _ => none

def arithmeticLine : Source.WordArithmetic → String
  | .checked => "arithmetic checked"
  | .wrapping => "arithmetic wrapping"

namespace StaticBlock

/-- The first segment can be a prefix of the directive, a parameter,
    or an interpolation. Other rows cannot emit the directive. -/
def candidate (names : Array String) (row : String) :=
  row.front == '{' ||
    let stem := row.takeWhile Template.nameChar
    !stem.isEmpty && (names.contains stem || "arithmetic".startsWith stem)

def directives (b : StaticBlock) : Array String :=
  b.body.rows.filterMap fun line =>
    let row := line.drop b.body.indent
    if candidate b.family.names row then some row else none

def arithmetic? (b : StaticBlock) : Option Source.WordArithmetic :=
  let rows := b.directives
  if rows.isEmpty then none else
    b.family.rows.findSomeRev? fun values =>
      let env := Substitution.environment b.family.names values
      rows.findSomeRev? fun row => arithmeticMode? (Substitution.text row env).toSubstring

end StaticBlock
end Vive.Surface.Frame
