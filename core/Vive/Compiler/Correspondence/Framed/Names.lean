-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Numeric
import Vive.Source.Selectors

/-! The lexical environment of a framed call. An opened field is a
    distinct place. A nested binding can shadow an enclosing declaration. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface.Frame

structure Names where
  bindings : Std.HashMap String String := {}
  projections : Std.HashMap String String := {}
  procedure : Std.HashMap String String := {}

def Names.binding? (n : Names) (key : String) := boundPlace? n.bindings n.procedure key

/-- A whole-name binding wins. For a qualified place whose full name
    is unbound, rename just its root. -/
def Names.rename (n : Names) (word : String) : String :=
  let path := if word.contains '.' then match word.splitOn "." with
    | root :: fields => (n.binding? root).map (fun r => ".".intercalate (r :: fields))
    | [] => none
  else none
  (n.binding? word <|> path).getD word

/-- Each opened field supplies the physical root for the next field. -/
def Names.fields (n : Names) (root : String) (fields : List String) : String :=
  fields.foldl (fun place field =>
    let path := place ++ "." ++ field
    n.projections.getD path path) root

def Names.project (n : Names) (path : String) : String := Id.run do
  if n.projections.isEmpty || !path.contains '.' then return path
  let root :: fields := path.splitOn "." | return path
  return n.fields root fields

def Names.place (n : Names) (word : String) := n.project (n.rename word)

/-- Opening the physical record still applies after resolving a short name. -/
theorem Names.bound_place (n : Names) {name : String} (h : n.bindings[name]? = some path) :
    n.place name = n.project path := by
  simp [Names.place, Names.rename, Names.binding?, boundPlace?, h]

theorem Names.opened_field (n : Names) (h : n.projections[root ++ "." ++ field]? = some slot) :
    n.fields root (field :: rest) = n.fields slot rest := by
  simp [Names.fields, Std.HashMap.getD_eq_getD_getElem?, h]

/-- Resolve a window's base and coordinates with the same lexical rules. -/
def Names.argument (n : Names) (word : String) : String :=
  match word.splitOn "[" with
    | [base, rest] =>
      if rest.endsWith "]" then
        let coords := ((rest.dropRight 1).splitOn ",").map n.place
        n.place base ++ "[" ++ ",".intercalate coords ++ "]"
      else n.place word
    | _ => n.place word

def Names.operands (env : Names) (words : List String) :=
  let op := words.headD ""
  let targets := Source.Targets.indices words
  words.zipIdx.map fun (w, i) =>
    if i == 0 || targets.contains i || Source.selector op i then w else env.argument w

structure Requests where
  outer : Std.HashSet String := {}
  modes : Std.HashMap String CallMode := {}

def Requests.merged (old : Option CallMode) (request : CallMode) :=
  if request == .take || old == some .take then CallMode.take
  else if request == .edit || old == some .edit then .edit
  else .read

def Requests.add (r : Requests) (place : String) (request : CallMode) : Requests :=
  let old := r.modes[place]?
  let mode := Requests.merged old request
  if r.outer.contains place ∧ old != some mode then
    {r with modes := r.modes.insert place mode}
  else r

/-- Lexical place bindings and their current declared types. -/
structure PlaceScope where
  names : Names
  types : Std.HashMap String String
  shapes : Surface.Frame.RecordShapes

def PlaceScope.word? (scope : PlaceScope) : Surface.Expr → Option String
  | .name n =>
    let key := scope.names.place n.text
    if scope.types[key]?.any scope.shapes.isWord then some key else none
  | _ => none

end Vive.Compiler.Correspondence.Framed
