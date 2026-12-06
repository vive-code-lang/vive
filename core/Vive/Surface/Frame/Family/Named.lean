-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Template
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
  let (value,next) ← Pass.finish p {path,tokens}
  if next.pos+1 == tokens.size then return value
  let found := tokens[next.pos]!
  failAt path found.toSite "S_SYNTAX" s!"expected <eof>, found {found.text}"

def moreParameters : Parse Bool := do
  let next := (← peek).text
  return next != "local" && next != "<eof>"

def plainParameters : Parse (Array String) := do
  unless ← moreParameters do return #[]
  let names ← Family.series (Family.parameter false) moreParameters
  unless Vive.allDistinct (names.toList.map Family.unbraced) do
    syntaxError (← peek) "duplicate family parameter"
  return names

def formals : Parse (Array String) := do
  unless ← accept "(" do return ← plainParameters
  if ← accept ")" then return #[]
  Family.parameters true

def header (statements : Bool) : Parse (Token × Array String) := do
  expect (if statements then "fragment" else "family")
  return (← identifier,← formals)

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

/-- Keep the cells of a compact row apart until the consuming static
    header determines the number of columns. -/
def moreCells : Parse Bool := do
  let next := (← peek).text
  return next != "," && next != "]" && next != "<eof>"

def argumentRow : Parse String := do
  if (← peek).text == "(" then return ← grouped "(" ")" Family.value
  let xs ← Family.series Family.value moreCells
  return " ".intercalate xs.toList

/-- Numbers between holes must be integer tokens, even when a floating
    exponent would consist entirely of name characters. -/
def namePiece (t : Token) : Bool :=
  if t.text.front.isDigit then
    let hex := t.text.startsWith "0x"
    (number.readDigits t.text hex (if hex then 2 else 0) 0 true).isSome
  else !t.text.isEmpty

def namePart? (ts : Array Token) (i : Nat) : Option (Nat × String) :=
  if i < ts.size then
    let (j,t) := Template.entry ts i
    let valid := if j == i+1 then Identifier.valid t.text else ts.all namePiece i j
    if valid then some (j,t.text) else none
  else none

/-- A fragment can forward a name that its enclosing static loop will
    finish expanding. Keep the token boundaries for marked local names. -/
def composed? (ts : Array Token) (i : Nat) : Option (Nat × String) := do
  guard (ts[i]?.any (·.text == "{") || ts[i+1]?.any fun t => t.text == "{" || t.text == ":")
  let (j,head) ← namePart? ts i
  if ts[j]?.any (·.text == ":") && ts[j+1]?.any (·.text == ":") then
    let (k,member) ← namePart? ts (j+2)
    return (k,head ++ "::" ++ member)
  guard (i+1 < j)
  return (j,head)

def argument (packed := true) : Parse String := do
  let s ← get
  if let some (stop,name) := composed? s.tokens s.pos then
    set {s with pos := stop}
    return name
  if packed then grouped "[" "]" argumentRow else Family.value

/-- Mark tokens in the resulting value, including the spaces retained
    between cells of a compact table row. -/
def marks (row : RowOrigin) (start stop : Cursor) (value : String) : LocalMarks := Id.run do
  let mut rest := value.toSubstring
  let mut offset := 0
  let mut out := []
  for t in start.tokens[start.pos:stop.pos] do
    if rest.front == ' ' then
      rest := rest.drop 1
      offset := offset+1
    let size := t.text.length
    if row.marked t.column size then out := (offset,size) :: out
    offset := offset+size
    rest := rest.drop size
  return out

def markedArgument (row : RowOrigin) (packed := true) : Parse (String × LocalMarks) := do
  let start ← get
  let value ← argument packed
  return (value,marks row start (← get) value)

def actuals (parameters : Array String) (origin : Option RowOrigin) (paren := true) : Parse (Array String × LocalKeys) := do
  let some row := origin | return (← Family.cells (argument paren) parameters.size #[] paren,[])
  let pairs ← Family.cells (markedArgument row paren) parameters.size #[] paren
  let keys := (parameters.toList.zip pairs.toList).filterMap fun (param,_,roles) =>
    if roles.isEmpty then none else some (param,roles)
  return (pairs.map Prod.fst,keys)

def operands (parameters : Array String) (origin : Option RowOrigin) : Parse (Array String × LocalKeys) := do
  let paren ← accept "("
  let operands ← actuals parameters origin paren
  if paren then expect ")"
  return operands

def call (families : DeclarationFamilies) (statements : Bool) (origin : Option RowOrigin := none) : Parse Use := do
  expect (if statements then "expand" else "instantiate")
  let name ← identifier
  let some family := families[name.text]? | syntaxError name s!"unknown declaration family '{name.text}'"
  if family.statements != statements then syntaxError name "template used in the wrong context"
  let (values,keys) ← operands family.parameters origin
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
