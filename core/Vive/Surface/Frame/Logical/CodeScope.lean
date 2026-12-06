-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Codes
import Vive.Surface.Frame.Logical.Calls

/-! Resolve relative members in the vocabulary named by the author.
    Explicit names retain their spelling through static expansion. -/
namespace Vive.Surface.Frame.Logical.CodeScope

abbrev Issue := Site × String

def declaration (ts : Array Token) : Except Issue (Nat × List Token) := do
  let stop := Calls.through ts.size (fun i => ts[i]!.line == ts[0]!.line && ts[i]!.text != "<eof>") 2
  let mut names := #[]
  for i in [2:stop] do
    let token := ts[i]!
    if i % 2 == 0 then
      unless Identifier.valid token.text do throw (token.toSite,"expected a code family name")
      names := names.push token
    else unless token.text == "," do throw (token.toSite,"separate code families with a comma")
  if stop % 2 == 0 then throw (ts[stop-1]!.toSite,"expected a code family name")
  unless Vive.allDistinct (names.toList.map (·.text)) do throw (ts[0]!.toSite,"duplicate code family")
  return (stop,names.toList)

def fileNames (path : String) (ts : Array Token) : Except String (List Token) :=
  match declaration ts with
  | .error (site,msg) => failAt path site "S_SYNTAX" msg
  | .ok (_,names) => .ok names

abbrev Families := List (String × CodeGroup)

def settings (ts : Array Token) (codes : Codes) (inherited : List Token) : Except Issue (Nat × Families) := do
  let (start,names) ←
    if ts[0]?.any (·.text == "codes") && ts[1]?.any (·.text == ":") &&
        ts[2]?.any (fun t => t.line == ts[0]!.line && t.text != ":") then do
      let (stop,names) ← declaration ts
      if let some next := ts[stop]? then
        if next.text != "<eof>" && next.column != ts[0]!.column then
          throw (next.toSite,"align the procedure body with its code family")
      pure (stop,names)
    else pure (0,inherited)
  let groups ← names.mapM fun t => do
    let some group := codes.group? t.text | throw (t.toSite,s!"unknown code family '{t.text}'")
    return (t.text,group)
  return (start,groups)

-- The final spelling of a member is known after static substitution.
def family (groups : Families) (member : String) : Except String String := do
  unless Identifier.valid member do throw "write the family name before '::'"
  let mut found := none
  for (name,group) in groups do
    if group.byName.contains member then
      if let some first := found then
        throw s!"ambiguous code '::{member}'. Write '{first}::{member}' or '{name}::{member}'"
      found := some name
  let some name := found | throw s!"no selected family declares '::{member}'"
  return name

/-- Anchor the implicit family at the first colon. -/
def relative (ts : Array Token) (i : Nat) : Bool :=
  ts[i]!.text == ":" && ts[i+1]!.text == ":" && Template.adjacent ts i &&
    !(Template.adjacent ts (i-1) &&
      (Identifier.valid ts[i-1]!.text || ts[i-1]!.text == "}"))

inductive Spelling where
  | keep
  | prefix (name : String)
  | join (word : String)

/-- Bind a single qualifier immediately. When resolution depends on a
    member, keep the relative operator as one token through expansion. -/
def bindName (ts : Array Token) (groups : Families) (i : Nat) : Except String Spelling :=
  if !relative ts i then .ok .keep
  else if let [(name,_)] := groups then .ok (.prefix name)
  else .ok (.join "::")

def lookup (ts : Array Token) (groups : Families) (i : Nat) : Except String Spelling := do
  if ts[i]!.text != "::" then return .keep
  let member := ts[i+1]!.text
  let name ← family groups member
  return .join s!"{name}::{member}"

@[specialize] def spell (edit : Nat → Except String Spelling)
    (ts : Array Token) (i : Nat) (out : Array Token) : Except Issue (Array Token) :=
  if h : i+1 < ts.size then
    let t := ts[i]
    match edit i with
    | .error msg => .error (t.toSite,msg)
    | .ok .keep => spell edit ts (i+1) (out.push t)
    | .ok (.prefix name) => spell edit ts (i+1) ((out.push (t.toSite.token name)).push t)
    | .ok (.join word) => spell edit ts (i+2) (out.push (t.toSite.token word))
  else .ok (out.push ts.back!)
termination_by ts.size-i

def atPath (path : String) : Except Issue α → Except String α
  | .error (site,msg) => failAt path site "S_SYNTAX" msg
  | .ok result => .ok result

@[specialize] def apply (path : String) (ts : Array Token) (start : Nat) (active : Bool)
    (edit : Nat → Except String Spelling) : Except String (Array Token) :=
  if !active || ts.isEmpty then .ok ts else atPath path (spell edit ts start #[])

def read (path : String) (ts : Array Token) (codes : Codes) (inherited : List Token) :
    Except String (Families × Array Token) := do
  let (start,groups) ← atPath path (settings ts codes inherited)
  let body ← apply path ts start (!groups.isEmpty) (bindName ts groups)
  return (groups,body)

def resolve (path : String) (groups : Families) (ts : Array Token) : Except String (Array Token) :=
  apply path ts 0 (!groups.tail.isEmpty) (lookup ts groups)

end Vive.Surface.Frame.Logical.CodeScope
