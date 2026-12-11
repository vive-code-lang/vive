-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Dimensions
import Vive.Surface.Frame.Logical.SetList

/-! Resolve relative members in the vocabulary named by the author.
    Explicit names retain their spelling through static expansion. -/
namespace Vive.Surface.Frame.Logical.CodeScope

abbrev Issue := Site × String

/-- Consult the file's selected names after exact local and imported
    families. Short names follow the same prefix choice as nominal types. -/
def withTypes (codes : Codes) (types : TypeNames) : Codes :=
  if types.isEmpty || (codes.direct.isEmpty && codes.indirect.isNone) then codes else
  let provider? := fun name => (codes.group? name).map (·.family) <|> types.provider? name
  let names := {types with provider?}
  let lookup := fun name => codes.indirect.bind (· name) <|> (names.lookup? name).bind codes.group?
  let observe? := if names.prefixes.isEmpty then none else some (fun name seen => names.queries name seen)
  {codes with indirect := some lookup, ambiguity? := names.ambiguity?, observe?}

private def star (ts : Array Token) (i : Nat) : Bool :=
  ts[i+1]!.text == ":" && ts[i+2]!.text == ":" && ts[i+3]!.text == "*" &&
    Template.adjacent ts i && Template.adjacent ts (i+1) && Template.adjacent ts (i+2)

def declaration (ts : Array Token) : Except Issue (Nat × List CodeSelection) := do
  let stop := Calls.through ts.size (fun i => ts[i]!.line == ts[0]!.line && ts[i]!.text != "<eof>") 2
  let mut opened := false
  let mut names : Array CodeSelection := #[]
  let mut next := 2
  for i in [2:stop] do
    if i != next then continue
    let token := ts[i]!
    if !opened && token.text == "*" then
      opened := true
      next := i + 1
      continue
    unless Identifier.valid token.text do throw (token.toSite,"expected a code family name")
    let suffix := i+3 < stop && star ts i
    names := names.push ⟨token,opened || suffix⟩
    let after := if suffix then i+4 else i+1
    if after < stop && ts[after]!.text != "," then
      if Template.adjacent ts (after-1) then
        throw (ts[after]!.toSite,"separate code families with a space or comma")
      next := after
    else next := after + 1
  if next == stop then throw (ts[stop-1]!.toSite,"expected a code family name")
  unless Vive.allDistinct (names.toList.map (·.family.text)) do throw (ts[0]!.toSite,"duplicate code family")
  return (stop,names.toList)

def fileNames (path : String) (ts : Array Token) : Except String (List CodeSelection) :=
  match declaration ts with
  | .error (site,msg) => failAt path site "S_SYNTAX" msg
  | .ok (_,names) => .ok names

structure Selection where
  name : String
  group : CodeGroup
  opened : Bool

abbrev Families := List Selection

/-- Resolve one spelling through the selected dictionaries. Qualification
    and explicit imports use the same ambiguity rule. -/
private def selected? (groups : Families) (member qualifier : String) : Except String (Option (Selection × Nat)) := do
  let mut found := none
  for g in groups do
    if let some n := g.group.byName[member]? then
      if let some (first,_) := found then
        throw s!"ambiguous code '{qualifier}{member}'. Write '{first.name}::{member}' or '{g.name}::{member}'"
      found := some (g,n)
  return found

/-- A single opened family lends its dictionary. For several, index
    only spellings in this body's expanded tokens, once per name. -/
def symbols (groups : Families) (tokens : Array Token) : CodeIndex := Id.run do
  let chosen := groups.filter (·.opened)
  if chosen.isEmpty then return .none
  if let [only] := chosen then return .single only.group
  let mut index : Std.HashMap String (Except String (Option (CodeGroup × Nat))) := {}
  for t in tokens do
    if !Identifier.valid t.text || index.contains t.text then continue
    let value := (selected? chosen t.text "").map (Option.map fun (sel,n) => (sel.group,n))
    index := index.insert t.text value
  return .merged index

/-- Capture the spellings after substitution and before layout erases
    selectors and qualified members. A nominal added under any competing
    prefix can change this choice on a warm build. -/
def queries (codes : Codes) (groups : Families) (ts : Array Token)
    (initial : Std.HashSet String) : Std.HashSet String := Id.run do
  let some observe := codes.observe? | return initial
  let mut seen := groups.foldl (fun acc g => observe g.name acc) initial
  for h : i in [:ts.size] do
    let word := ts[i].text
    if let some label := Codes.codeAt? word ts i codes then
      seen := observe label.family seen
    else if ts[i-1]!.text == "as" ||
        (ts[i+1]?.any (·.text == ".") && (ts[i+2]?.any (·.text == "len") || ts[i+3]?.any (·.text == "["))) ||
        (ts[i-1]!.text == "(" && ["nameof","maskof"].contains ts[i-2]!.text) then
      seen := observe word seen
  return seen

def settings (ts : Array Token) (codes : Codes) (inherited : List CodeSelection) : Except Issue (Nat × Families) := do
  let (start,names) ←
    if ts[0]?.any (·.text == "codes") && ts[1]?.any (·.text == ":") &&
        ts[2]?.any (fun t => t.line == ts[0]!.line && t.text != ":") then do
      let (stop,names) ← declaration ts
      if let some next := ts[stop]? then
        if next.text != "<eof>" && next.column != ts[0]!.column then
          throw (next.toSite,"align the procedure body with its code family")
      pure (stop,names)
    else pure (0,inherited)
  let groups ← names.mapM fun ⟨t,opened⟩ => do
    let some group := codes.group? t.text | throw (t.toSite,codes.unknownFamily t.text)
    return Selection.mk t.text group opened
  unless Vive.allDistinct (groups.map (·.group.family)) do
    throw (names.head!.family.toSite,"duplicate code family")
  return (start,groups)

-- The final spelling of a member is known after static substitution.
def family (groups : Families) (member : String) : Except String String := do
  unless Identifier.valid member do throw "write the family name before '::'"
  let some (chosen,_) ← selected? groups member "::" | throw s!"no selected family declares '::{member}'"
  return chosen.name

/-- Anchor the implicit family at the first colon. -/
def relative (ts : Array Token) (i : Nat) : Bool :=
  ts[i]!.text == ":" && ts[i+1]!.text == ":" && Template.adjacent ts i &&
    !(Template.adjacent ts (i-1) &&
      (Identifier.valid ts[i-1]!.text || ts[i-1]!.text == "}"))

inductive Spelling where
  | keep
  | prefix (name : String)
  | join (word : String) (extra : Nat)

/-- Bind a single qualifier immediately. When resolution depends on a
    member, keep the relative operator as one token through expansion. -/
def bindName (ts : Array Token) (groups : Families) (i : Nat) : Except String Spelling :=
  if !relative ts i then .ok .keep
  else if let [one] := groups then .ok (.prefix one.name)
  else .ok (.join "::" 1)

def lookup (ts : Array Token) (groups : Families) (i : Nat) : Except String Spelling := do
  if ts[i]!.text != "::" then return .keep
  let member := ts[i+1]!.text
  let name ← family groups member
  return .join s!"{name}::{member}" 1

@[specialize] def spell (edit : Nat → Except String Spelling)
    (ts : Array Token) (i : Nat) (out : Array Token) : Except Issue (Array Token) :=
  if h : i+1 < ts.size then
    let t := ts[i]
    match edit i with
    | .error msg => .error (t.toSite,msg)
    | .ok .keep => spell edit ts (i+1) (out.push t)
    | .ok (.prefix name) => spell edit ts (i+1) ((out.push (t.toSite.token name)).push t)
    | .ok (.join word extra) => spell edit ts (i+1+extra) (out.push {t.toSite.token word with width := t.widthThrough ts[i+extra]!})
  else .ok (out.push ts.back!)
termination_by ts.size-i

def atPath (path : String) : Except Issue α → Except String α
  | .error (site,msg) => failAt path site "S_SYNTAX" msg
  | .ok result => .ok result

@[specialize] def apply (path : String) (ts : Array Token) (start : Nat) (active : Bool)
    (edit : Nat → Except String Spelling) : Except String (Array Token) :=
  if !active || ts.isEmpty then .ok ts else atPath path (spell edit ts start #[])

def prepare (path : String) (ts : Array Token) (start : Nat) (groups : Families) :=
  let marks := SetList.commas ts
  if marks.isEmpty then apply path ts start (!groups.isEmpty) (bindName ts groups)
  else apply path ts start true fun i =>
    if marks.contains i then .ok (.prefix ",")
    else if groups.isEmpty then .ok .keep
    else bindName ts groups i

def read (path : String) (ts : Array Token) (codes : Codes) (inherited : List CodeSelection) :
    Except String (Families × Array Token) := do
  let (start,groups) ← atPath path (settings ts codes inherited)
  let body ← prepare path ts start groups
  return (groups,body)

namespace Formula

/-- Use only the families selected by this body. Its dependency record
    already includes these names even when a formula becomes a literal. -/
def length? (groups : Families) (name : String) : Option Nat :=
  (groups.find? (·.name == name)).map (·.group.members.size)

def opener (ts : Array Token) (i : Nat) :=
  ts[i]?.any (·.text == "{") && ts[i+1]?.any (·.text == "(") && Template.adjacent ts i

def present (ts : Array Token) : Bool := Id.run do
  for i in [:ts.size] do
    if opener ts i then return true
  return false

def head? (ts : Array Token) (i : Nat) : Option (String × Nat) :=
  if opener ts i then some ("",i+1)
  else if opener ts (i+1) && Template.adjacent ts i && Identifier.valid ts[i]!.text then
    some (ts[i]!.text,i+2)
  else none

/-- Translate an arithmetic placeholder after static substitution. A name
    immediately before its opening brace receives the decimal suffix. -/
def splice (groups : Families) (ts : Array Token) (i : Nat) : Except String Spelling := do
  let some (name,start) := head? ts i | return .keep
  let read := expression <* expect "}"
  let .ok (e,s) := read.finish {path := "",tokens := ts,pos := start} |
    throw "expected a word expression and a closing '}'"
  let some w := Dimension.fold (length? groups) e | throw "expected constant arithmetic in a computed name"
  unless 0 ≤ w && w < UInt64.size do throw "computed name needs an unsigned word"
  return .join (name ++ toString w) (s.pos-(i+1))

end Formula

def resolve (path : String) (groups : Families) (ts : Array Token) : Except String (Array Token) := do
  let ts ← apply path ts 0 (Formula.present ts) (Formula.splice groups ts)
  apply path ts 0 (!groups.tail.isEmpty) (lookup ts groups)

end Vive.Surface.Frame.Logical.CodeScope
