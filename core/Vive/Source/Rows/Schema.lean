-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows.Physical
import Vive.Source.Catalog

/-! Roles in a data declaration. Options, permissions and schema
    boundaries are written in the template. Field names, annotations
    and selected values belong to their own suppliers. -/
namespace Vive.Source.Rows.Schema
open Physical (Part)

private def kinds := ["record","variant","resource","packed","type","domain","bytefields","frame","codes","table","map","arithmetic"]
private def modifiers := ["pub","static","opaque","mobile","sealed","private"]

def starts (text : Substring) :=
  let bare := RowHead.bare text
  let bare := (RowHead.after? bare "static").getD bare
  RowHead.anyWord bare (kinds ++ modifiers.drop 2)

def candidate (ts : Array Surface.Token) :=
  (ts.find? (!modifiers.contains ·.text)).any (kinds.contains ·.text)

def heading? (ws : List String) : Option String := do
  let key :: name :: _ := ws.dropWhile (modifiers.contains ·) | none
  guard (kinds.contains key && ![":=", "=", "("].contains name)
  return key

inductive Form where
  | heading
  | fields (variant : Bool) (inside derives : Bool := false)
  | frame (fields : List String)
  | columns (table : Bool)
  | literal
  | operand

def body? (key : String) (ws : List String) : Option Form :=
  let bare := ws.dropWhile (modifiers.contains ·)
  match key with
  | "record" | "resource" | "packed" | "bytefields" => some (.fields false)
  | "variant" => some (.fields true)
  | "frame" => some (.frame ((bare.drop 2).map (fun w => w.takeWhile (· != ':'))))
  | "table" =>
    if (ws.takeWhile (modifiers.contains ·)).contains "static" then some .literal
    else some (if bare.length == 2 then .columns true else .operand)
  | "codes" =>
    if (catalog bare).isInline then none
    else some (if (catalog bare).schema?.isNone then .columns false else .operand)
  | _ => none

/-- Parentheses continue a field selection or the initializers of a
    zero value. After the closing word the same field list resumes. -/
def continuation (form : Form) (ws : List String) :=
  let tail := match form with
    | .heading => (ws.dropWhile (modifiers.contains ·)).drop 2
    | _ => ws
  let form := match form with
    | .heading => ((heading? ws).bind (body? · ws)).getD .operand
    | _ => form
  match form with
  | .fields tag _ derives => Form.fields tag true (derives || tail.contains "derive")
  | _ => form

/-- Derive the written prefix from the same option entries as the
    nominal reader. Each present option owns its following operands. -/
private def layout (ws : List String) : List Part := Id.run do
  let m := recordMembers ws labelName
  let k := Part.keyword
  let x := Part.operand
  let mut out := []
  if m.peer.isSome then out := [k,k,x]
  if m.reprC then out := out ++ [k,k]
  if m.alignment.isSome then out := out ++ [k,x]
  if m.allocator.isSome then out := out ++ [k,k,x,x]
  if let some d := m.disposer then out := out ++ (if d.startsWith "fp:" then [k,k,k,x] else [k,k,x])
  if m.anchor.isSome then out := out ++ [k,x]
  if m.viaField.isSome then out := out ++ [k,x]
  if m.paired.isSome then out := out ++ [k,x,x]
  if m.fields.head? == some "vtable" || (m.fields matches ["dynamic",_]) then out := out ++ [k]
  return out

private def fields (variant : Bool) (words : List String) (inside derives := false) : List Part :=
  read words true derives inside
where
  read : List String → Bool → Bool → Bool → List Part
    | [],_,_,_ => []
    | word :: ws,first,derives,inside =>
      let derives := derives || word == "derive"
      let mark := !inside && (first && !variant && RecordMembers.isMarker word || derives) ||
        (word matches "(" | ")" | "|" | "=" | ",")
      let part := if mark then Part.keyword else .slot
      part :: read ws (!RecordMembers.bare word first) derives (if word == "(" then true else word != ")" && inside)

private def columns (table : Bool) : List String → List Part
  | "columns" :: ws => if table || ws.any (·.contains ':') then .keyword :: ws.map fun _ => .slot else []
  | _ => []

private def codes : List String → List Part
  | "c" :: name :: ws => if name.startsWith "VIVE_CODES_" then .keyword :: .operand :: codes ws else .keyword :: codes (name :: ws)
  | ["c"] => [.keyword]
  | "lookup" :: _ :: "by" :: _ :: ws => .keyword :: .operand :: .keyword :: .operand :: codes ws
  | "lookup" :: _ :: ws => .keyword :: .operand :: codes ws
  | "=" :: _ => [.keyword]
  | ws => columns false ws

private def suffix (key : String) (ws : List String) : List Part :=
  match key with
  | "table" => ws.mapIdx fun i w => if w == "=" || (i == 1 && w == "offsets") then .keyword else .operand
  | "codes" => codes ws
  | "map" =>
    let n := (ws.head? == some "reverse").toNat
    ws.mapIdx fun i w => if i < n || (i == n && w == "inplace") || (i == n+3 && w == "with") ||
      w == "!{spawn}" || w == "!{}" then .keyword else .operand
  | "type" | "domain" => if ws.head? == some "=" then [.keyword] else []
  | "frame" | "packed" | "bytefields" => ws.map fun _ => .slot
  | _ =>
    let opts := layout ws
    opts ++ fields (key == "variant") (ws.drop opts.length)

def roles (form : Form) (words : List String) : Array Part := Id.run do
  match form with
  | .operand | .literal => return #[]
  | .frame _ => return #[.keyword]
  | .columns table => return (columns table words).toArray
  | .fields variant inside derives => return (fields variant words inside derives).toArray
  | .heading =>
    let tail := words.dropWhile (modifiers.contains ·)
    let kind :: _ :: rest := tail | return #[]
    let opts := List.replicate (words.length-tail.length+1) Part.keyword
    if kind == "arithmetic" then return (opts ++ [Part.keyword]).toArray
    return (opts ++ Part.name :: suffix kind rest).toArray

def localField (form : Form) (words : List String) (i : Nat) (word : String) :=
  match form with
  | .frame fields => i ≥ (if words.head? == some "state" then 2 else 1) && fields.contains word
  | _ => false

structure Shape where
  form : Form
  annotated : Bool

private def label (s : String) :=
  Identifier.valid (if s.startsWith "{" && s.endsWith "}" then (s.drop 1).dropRight 1 else s)

/-- A nonempty name cannot change the syntax of an explicit
    name:type pair. Bare groups require the clause reader. -/
def annotated (words : List String) (parts : Array Part) :=
  parts.size == words.length && (words.zip parts.toList).all fun (w,p) =>
    match p with
    | .keyword => Identifier.valid w
    | .name => label w
    | .slot => match w.splitOn ":" with
      | [n,t] => label n && label t
      | _ => false
    | _ => false

def check (shape : Shape) (origin : Surface.Frame.RowOrigin) (text : String) : Except (Nat × String) Unit := do
  let stop := Surface.Frame.Replacement.stop origin.changes
  if stop == 0 || (shape.form matches .operand) then return
  let ws := Source.tokens text
  let parts := roles shape.form ws
  let take := fun col word =>
    if origin.lexical ((Surface.Site.atPosition origin.number col).token word) then Except.ok ()
    else .error (origin.column col,word)
  foldWords ⟨origin.number,text.toSubstring⟩ ws false () fun _ i _ col word => do
    if col > stop then return
    let some part := parts[i]? | return
    if part matches .slot then
      if word.startsWith ".." then take col ".."
      if word.contains '=' then take (col + (word.takeWhile (· != '=')).length) "="
    Physical.require part take col word

end Vive.Source.Rows.Schema
