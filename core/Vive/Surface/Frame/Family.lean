-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Fragment
import Vive.Surface.Frame.Operands

namespace Vive.Surface.Frame

def bindName (bindings : Std.HashMap String String) (name : String) : String :=
  if name.contains '{' then Substitution.text name bindings else bindings.getD name name

/-- Instantiate one row while translating columns into the containing
    scope. Token line numbers and constructor metadata stay intact. -/
def bindRow (names values : Array String) (removed : Nat) (template : Array Token) :=
  let bindings := Substitution.environment names values
  template.map fun t => {t with text := bindName bindings t.text,column := t.column-removed}

/-- Emit each row together with the template and columns it came from. -/
def expandFamilies (path source : String) (imports : DeclarationFamilies := {})
    (codes : Codes := {}) : Except String (Option Expansion) := do
  FamilyFragment.finish path (← FamilyPass.prepare path source imports codes)

end Vive.Surface.Frame
