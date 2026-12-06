-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Private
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
  locals? : Option (Array String) := none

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

def localName : Parse String := do
  expect "{"
  let key ← identifier
  expect "}"
  return key.text

def definition (statements : Bool) : Parse (Token × Array String × Option (Array String)) := do
  let (name,args) ← header statements
  if !statements then return (name,args,none)
  unless ← accept "local" do return (name,args,none)
  let keys ← Family.series localName (accept ",")
  unless Vive.allDistinct (args.toList.map Family.unbraced ++ keys.toList) do
    syntaxError name "duplicate fragment name"
  return (name,args,some keys)

structure Use where
  name : String
  family : DeclarationFamily
  bindings : Substitution.Bindings
  keys : LocalKeys := []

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

/-- The argument grammar retains each token, removing only the spacing
    between them. Preserve marked token positions in the resulting value. -/
def marks (row : RowOrigin) (start stop : Cursor) : LocalMarks := Id.run do
  let mut offset := 0
  let mut out := []
  for t in start.tokens[start.pos:stop.pos] do
    let size := t.text.length
    if row.marked t.column size then out := (offset,size) :: out
    offset := offset+size
  return out

def markedArgument (row : RowOrigin) : Parse (String × LocalMarks) := do
  let start ← get
  let value ← argument
  return (value,marks row start (← get))

def actuals (parameters : Array String) (origin : Option RowOrigin) : Parse (Array String × LocalKeys) := do
  let some row := origin | return (← Family.cells argument parameters.size #[],[])
  let pairs ← Family.cells (markedArgument row) parameters.size #[]
  let keys := (parameters.toList.zip pairs.toList).filterMap fun (param,_,roles) =>
    if roles.isEmpty then none else some (param,roles)
  return (pairs.map Prod.fst,keys)

def call (families : DeclarationFamilies) (statements : Bool) (origin : Option RowOrigin := none) : Parse Use := do
  expect (if statements then "expand" else "instantiate")
  let name ← identifier
  let some family := families[name.text]? | syntaxError name s!"unknown declaration family '{name.text}'"
  if family.statements != statements then syntaxError name "template used in the wrong context"
  expect "("
  let (values,keys) ← actuals family.parameters origin
  expect ")"
  return ⟨name.text,family,Std.HashMap.ofList (family.parameters.toList.zip values.toList),keys⟩

def application (path line : String) (number : Nat) (families : DeclarationFamilies) (statements := false) :=
  readLine (call families statements) path line number

def invoke (path : String) (r : ExpandedRow) (fs : DeclarationFamilies) :=
  let origin := if r.origin.fragment.isSome then some r.origin else none
  readLine (call fs true origin) path r.text r.origin.number

/-- Root positions are physical ordinals after declarations expand.
    Nested positions belong to their provider's ordered body. -/
structure Active where
  root : Nat
  parents : List (String × Nat) := []

def Use.scoped (u : Use) (first : Nat) (active : Active) : Use :=
  match u.family.locals? with
  | none => u
  | some locals =>
    let address := (first :: active.root :: active.parents.map Prod.snd).map toString
    let stem := privateStem ++ String.intercalate "_" address ++ "_"
    let (bindings,keys) := locals.toList.zipIdx.foldl (fun (bindings,keys) (label,i) =>
      let key := "{" ++ label ++ "}"
      let value := stem ++ toString i
      (bindings.insert key value, (key,[(0,value.length)]) :: keys)) (u.bindings,u.keys)
    {u with bindings,keys}

end DeclarationFamily
end Vive.Surface.Frame
