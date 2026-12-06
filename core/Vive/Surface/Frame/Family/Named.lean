-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Header
import Vive.Surface.Frame.Substitution
import Vive.Source.AssemblyText

/-! A family or fragment has an ordered, possibly empty parameter
    list. Its use selects the definition in scope and reads one
    constant per parameter. -/
namespace Vive.Surface.Frame

structure DeclarationFamily where
  parameters : Array String
  body : Array String
  file : String
  firstLine : Nat
  indent : Nat
  statements : Bool
  arithmetic : Source.WordArithmetic
  literal : Source.AssemblyText.Literals body := ⟨_,rfl⟩

abbrev DeclarationFamilies := Std.HashMap String DeclarationFamily

namespace DeclarationFamily

def readLine (p : Parse α) (path line : String) (number : Nat) : Except String α := do
  let tokens ← lexFrame path line number
  return (← Pass.finish (p <* expect "<eof>") {path,tokens}).1

def header (statements : Bool) : Parse (Token × Array String) := do
  expect (if statements then "fragment" else "family")
  let name ← identifier
  expect "("
  let names ← if ← accept ")" then pure #[] else Family.parameters true
  return (name,names)

structure Use where
  name : String
  family : DeclarationFamily
  bindings : Substitution.Bindings

/-- Read a literal table as one template argument. The static loop
    consuming it checks the shape of the rows against its binders. -/
def grouped (left right : String) (item : Parse String) : Parse String := do
  if ← accept left then
    if left == "[" && (← peek).text == right then
      expect right
      return left ++ right
    let xs ← Family.series item (accept ",")
    expect right
    return left ++ String.intercalate "," xs.toList ++ right
  Family.value

def argument : Parse String :=
  grouped "[" "]" (grouped "(" ")" Family.value)

def call (families : DeclarationFamilies) (statements : Bool) : Parse Use := do
  expect (if statements then "expand" else "instantiate")
  let name ← identifier
  let some family := families[name.text]? | syntaxError name s!"unknown declaration family '{name.text}'"
  if family.statements != statements then syntaxError name "template used in the wrong context"
  expect "("
  let values ← Family.cells argument family.parameters.size #[]
  expect ")"
  return ⟨name.text,family,Std.HashMap.ofList (family.parameters.toList.zip values.toList)⟩

def application (path line : String) (number : Nat) (families : DeclarationFamilies) (statements := false) :=
  readLine (call families statements) path line number

end DeclarationFamily
end Vive.Surface.Frame
