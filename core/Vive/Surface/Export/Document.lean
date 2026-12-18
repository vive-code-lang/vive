-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.FieldProjection
import Vive.Source.Headers.Render
import Vive.Source.HeaderKinds
import Vive.Source.PathLiteral
import Vive.Source.Selectors
import Vive.Std.Manifest
import Vive.Identifier.Fresh
import Vive.Surface.Export.Body
import Vive.Surface.Export.Roles
import Vive.Surface.Frame.Family.Private
import Vive.Surface.Frame.TypeNames
import Vive.Surface.Token

namespace Vive.Surface.Export
open Source

/-- A row of generated Core and the Surface token that produced it. -/
structure Mapping where
  coreLine : Nat
  site : Site
  file : Option String

structure Document where
  text : String := ""
  lines : Nat := 0
  mapped : Bool := false
  mappings : Array Mapping := #[]

@[inline] private def Document.row (d : Document) (write : String → String)
    (site : Option Site := none) (file : Option String := none) : Document :=
  let next := d.lines + 1
  let d := match site with
    | some t => if d.mapped then {d with mappings := d.mappings.push ⟨next,t,file⟩} else d
    | none => d
  {d with text := (write d.text).push '\n', lines := next}

def Document.line (d : Document) (text : String)
    (site : Option Site := none) (file : Option String := none) : Document :=
  d.row (· ++ text) site file

/-- The unnamed result uses a compiler-only place in memory. Give it a
    fresh physical name in the header and every instruction of the text. -/
private def resultName? (d : Declaration) : Option String := do
  if let some (name,_) := d.sourceSlots.find? (·.2 == Frame.anonymousResult) then return name
  let proc ← d.procedure
  guard (proc.frame.ok.fields.contains Frame.anonymousResult)
  let locals := (leadingLocals d.body 0 []).1
  let occupied := Std.HashSet.ofList (slotNames proc.frame locals)
  return Identifier.fresh occupied.inner '_' "result"

private def renderWord (result? : Option String) (word : String) : String :=
  match result? with
  | none => word
  | some result =>
    (word.dropPrefix? Frame.anonymousResult).elim word (fun suffix => result ++ suffix.toString)

private def writeWords (result? : Option String) (words : List String) (text : String) : String :=
  match words with
  | [] => text
  | head :: tail =>
    tail.foldl (fun out w => out.push ' ' ++ renderWord result? w) (text ++ renderWord result? head)

private def importLabel (path : String) :=
  if Vive.Std.Library.all.any (·.name == path) then "std." ++ path
  else PathLiteral.render path

private def spellOperands (words : List String) : List String :=
  if !words.any (·.contains '-') then words else
    let target := fun w =>
      let name := Targets.name w
      if name == w then w else name ++ spellType (w.drop name.length)
    let typed? := Frame.TypeNames.mapTypeOperands? spellType spellType
    Frame.TypeNames.mapCoreWords words (spellFields · true) typed? target

private def writeHeader (name : Option String) (d : Declaration) (text : String) : String := Id.run do
  if (d.exported && d.procedure.isNone) || (Frame.TypeNames.declared? d).isSome then
    return writeWords name d.nominalWords text
  let words := match sourceHeader d.headerWords with
    | "import" :: path :: tail => "import" :: importLabel path :: tail
    | "pub" :: "import" :: path :: tail => "pub" :: "import" :: importLabel path :: tail
    | "bind" :: args => spellOperands ("bind" :: args)
    | "providers" :: paths => "providers" :: paths.map importLabel
    | other => other
  let physical := d.procedure.isSome || d.words.head? == some "frame"
  let words := if physical || (d.words matches ["table",_] | "codes" :: _) then spellFields words physical else words
  let some proc := d.procedure | return writeWords name words text
  let (pre,rest) := words.span (· != "(")
  let "(" :: rest := rest | return writeWords name words text
  let (args,tail) := rest.span (· != ")")
  let left := if pre.getLast? == some proc.name then "(" else " ("
  let text := writeWords name pre text ++ left
  let text := writeWords name args text ++ ") "
  return writeWords name tail.tail text

/-- A mapped root has an authored spelling. Restore the compact path
    when a field would otherwise be read as a continuation. -/
private def mappedFields (words : List String) : List String := Id.run do
  if let op :: dst :: root :: fields := words then
    if (op == "read.place" || op == "borrow.place") &&
        fields.any (fun key => (SourceSlots.operandLabel? key).isSome) then
      return Core.FieldProjection.words dst root (fields.map SourceSlots.operandLabel) (op == "borrow.place")
  return words

/-- A private worker can interleave named captures and anonymous
    results. Its physical header takes plain names in slot order. -/
private def physicalWorker (d : Declaration) : Declaration := Id.run do
  let some p := d.procedure | return d
  let reserved := d.sourceSlots.filterMap fun (key,_) => (SourceSlots.operandLabel? key).map (key,·)
  let paths := (p.frame.logical.bind (·.inputPaths?)).getD []
  let slots := reserved ++ paths.zipIdx.filterMap fun ((key,_),i) =>
    if Identifier.privateName key then some (key,s!"input{i}") else none
  if slots.isEmpty then return d
  let occupied := Std.HashSet.ofList (slotNames p.frame (leadingLocals d.body 0 []).1)
  let names := slots.map fun (key,n) => (key,Identifier.fresh occupied.inner '_' (n ++ "_"))
  let byName := Std.HashMap.ofList names
  let longest := Thunk.mk fun _ => names.mergeSort fun a b => a.1.utf8ByteSize >= b.1.utf8ByteSize
  let rename := fun (w : String) =>
    if let some n := byName[w]? then n
    else if w.contains '`' then longest.get.foldl (fun s (key,n) => s.replace key n) w
    else w
  let d := d.withFrame (p.frame.relabel rename)
  -- A literal can carry window bounds after its closing quote.
  let operand := fun w => if Core.ByteLiterals.quoted w then
      let bounds := (w.toSubstring.takeRightWhile (· != '"')).toString
      w.dropRight bounds.length ++ rename bounds
    else rename w
  return {d with body := d.body.map fun ln =>
    let (label,words) := Source.statement ln.words
    let words := words.mapIdx fun i w =>
      match byName[w]? with
      | some name => if Source.operandRole words i == .place then name else w
      | none => operand w
    {ln with content := .text ((label.map (· ++ ":")).toList ++ mappedFields words)}}

/-- A window keeps both scalar bounds in the operand token. Its base
    can be a byte literal containing brackets or other punctuation. -/
private def inputOperand (labels : Std.HashMap String String) (w : String) : String :=
  let slot := fun (n : String) =>
    if Identifier.privateName n && n.contains '.' then
      ".".intercalate ((n.splitOn ".").modifyHead fun root => labels.getD root root)
    else labels.getD n n
  if w.back == ']' && w.contains '[' then
    let tail := (w.toSubstring.takeRightWhile (· != '[')).toString
    let base := w.dropRight (tail.length + 1)
    let bounds := (tail.dropRight 1).splitOn ","
    slot base ++ "[" ++ ",".intercalate (bounds.map slot) ++ "]"
  else if w.contains '@' && !Core.ByteLiterals.quoted w then Frame.mapAnchors w slot
  else slot w

def Document.declarations (out : Document) (declarations : Array Declaration) (sourceFiles := true) :
    Document := Id.run do
  let mut out := out
  for d in declarations do
    -- The restored derive clause emits its own worker on the next read.
    if d.emptyValue?.isSome && d.procedure.isSome then continue
    let name := resultName? d
    let role? := roleHeader? d name out.lines
    let d := if role?.isSome then d else physicalWorker d
    if let some (groups,role) := role? then
      for sig in groups do out := out.line sig
      out := out.line role
    else if out.mapped && (d.header.content matches .text ("pub" :: "import" :: _)) then
      out := out.row (writeHeader name d) (some (Site.atPosition d.header.number d.header.column))
        (if sourceFiles then d.header.file else none)
    else out := out.row (writeHeader name d)
    let labels := if role?.isNone then {} else Source.inputNames (d.procedure.bind (·.frame.logical)) SourceSlots.operandName
    let instructions := d.procedure.isSome && d.words.head? != some "asm"
    for ln in d.body do
      let words := if labels.isEmpty then ln.words else mappedFields (ln.words.map (inputOperand labels))
      let words := if instructions then spellOperands words else words
      let (mark,op) := Source.statement words
      let site := if op.isEmpty || op.head? == some "locals" then none
        else some (Site.atPosition ln.number ln.column)
      let write := fun text => writeWords name words (if mark.isSome then text else text ++ "  ")
      out := out.row write site (if sourceFiles then ln.file else none)
    let kind := d.words.headD ""
    if ["proc","asm"].contains kind || (!["static","table","codes","frame"].contains kind && !d.body.isEmpty) then
      out := out.line "end"
  return out

end Vive.Surface.Export
