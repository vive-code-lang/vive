-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Document
import Vive.Surface.Frame.Logical.Provider
import Vive.Surface.Preamble

namespace Vive.Editor.Holes

open Surface (Token)
open Surface.Frame.Logical (implicitHeader explicitHeader)
open Lean.Lsp (Range TextEdit)

inductive Kind where
  | value
  | exit (ok : Bool)
  | assign (name : String) (inputLabel? : Option String)
  | statement
  deriving Inhabited, BEq

structure Hole where
  name : String
  marker : String
  kind : Kind
  range : Range
  mask : TextEdit

private def adjacent (a b : Token) := a.line == b.line && a.column + a.text.length == b.column

private def initializerLabel (marker : String) := marker ++ "_inputs"

/-- Exclusive end of a marker, including its optional adjacent name. -/
private def markerEnd? (ts : Array Token) (i : Nat) : Option Nat := do
  let a ← ts[i]?
  let b ← ts[i+1]?
  guard (a.text == "?" && b.text == "?" && adjacent a b)
  let named := ts[i+2]?.any fun t => adjacent b t && Identifier.valid t.text
  return if named then i+3 else i+2

private structure Marker where
  start : Nat
  stop : Nat
  depth : Nat
  frame : Bool
  raw : Bool

/-- Walk the token stream once. Only markers need the context used to
    suspend a frame or stand in for an unfinished value. -/
private def locate (tokens : Array Token) (braced : Bool) : Array Marker := Id.run do
  let mut depth := 0
  let mut frame := !braced
  let mut raw := false
  let mut marks := #[]
  for i in [:tokens.size-1] do
    let a := tokens[i]!
    let b := tokens[i+1]!
    let logical := a.text == "fn" || implicitHeader tokens i
    if depth == 0 && Identifier.valid b.text &&
        (logical || a.text == "proc" || (!braced && a.text == "implements")) then
      frame := true
      raw := !braced && !logical
    if a.text == "{" then depth := depth+1
    if a.text == "}" then depth := depth-1
    if braced && depth == 0 && [";","}"].contains a.text then frame := false
    if let some stop := markerEnd? tokens i then marks := marks.push ⟨i,stop,depth,frame,raw⟩
  return marks

private def Marker.mask (m : Marker) (doc : Document) (tokens : Array Token) (braced : Bool)
    (name marker : String) : Except String Hole := do
  let i := m.start
  let a := tokens[i]!
  let last := tokens[m.stop-1]!
  let range := doc.span (a,last)
  if !m.frame then return ⟨name,marker,.value,range,{range,newText := marker ++ "()"}⟩
  let raw := m.raw
  let depth := m.depth
  -- A missing frame expression suspends its path before assigning any
  -- outputs or satisfying an exit. All other paths remain checkable.
  let prior := tokens[i-1]!
  let same := braced || prior.line == a.line
  let next := tokens[m.stop]?
  unless next.all (fun t => t.text == ";" || (!braced && t.line > a.line)) do
    throw s!"{name}: select a whole frame expression or statement"
  let suspension := marker ++ if raw then ": jump " ++ marker else ":jump(" ++ marker ++ ")"
  let row := doc.row a.line
  let (kind,first,stop,text) ←
    if same && !raw && ["return","fail"].contains prior.text then do
      let text := if !braced && row[0]!.text == "if" then
        "\n" ++ String.mk (List.replicate (row[0]!.column + 1) ' ') ++ suspension
        else suspension
      pure (Kind.exit (prior.text == "return"),prior,last,text)
    else if same && !raw && depth == 0 && ["=","=>"].contains prior.text &&
        (braced || (explicitHeader row).any (·.text == "fn")) then do
      if braced then
        let some semi := next | throw s!"{name}: missing ';'"
        pure (.exit true,prior,semi, "{ " ++ suspension ++ "; }")
      else
        -- Keep the arrow that declares the anonymous result.
        let first := if prior.text == "=>" then a else prior
        pure (.exit true,first,last,"\n  " ++ suspension)
    else if same && !raw && ["=",":="].contains prior.text then do
      let mut head := i-2
      while head > 0 && !["{",";","}"].contains tokens[head-1]!.text &&
          (braced || tokens[head-1]!.line == a.line) do head := head-1
      let first := tokens[head]!
      if prior.text == ":=" || first.text == "let" then
        if prior.text == ":=" && tokens[head+1]!.text != ":" then
          throw s!"{name}: use 'name:Type := ??' or 'let name:Type = ??' for a local initializer"
        let target := if prior.text == ":=" then first else tokens[head+1]!
        let declared := doc.map.source.extract (Document.offset doc.map (doc.start target))
          (Document.offset doc.map (doc.start prior))
        -- The initializer sees the enclosing bindings. The new local
        -- supplies the destination and its type after the declaration.
        let before := initializerLabel marker
        let newline := "\n" ++ String.mk (List.replicate (first.column-1) ' ')
        let text := before ++ ":" ++ (if braced then " " else newline) ++ "let " ++ declared ++
          (if braced then "; " else newline) ++ suspension
        pure (.assign target.text (some before),first,last,text)
      else
        let mut start := i-2
        while start ≥ head+2 && tokens[start-1]!.text == "." do start := start-2
        let first := tokens[start]!
        let target := String.join ((tokens.extract start (i-1)).toList.map (·.text))
        -- A field may first open here. Keep its operand after the
        -- self-jump so Core allocates the partition without consuming it.
        let text := if start == i-2 then suspension else
          let newline := if braced then "; " else "\n" ++ String.mk (List.replicate (first.column-1) ' ')
          suspension ++ newline ++ "drop(" ++ target ++ ")"
        pure (.assign target none,first,last,text)
    else if !same || ["{",";","}"].contains prior.text then
      pure (.statement,a,last,suspension)
    else throw s!"{name}: select a return, fail, assignment, or whole statement"
  return ⟨name,marker,kind,range,{range := doc.span (first,stop),newText := text}⟩

/-- Marker tokens occur only in editor requests. Strings and comments belong to
    the ordinary lexer. Distinct names survive changes to neighboring branches. -/
def discover (doc : Document) : Except String (Array Hole) := do
  let tokens := doc.rows.flatten
  let braced := Surface.Preamble.present doc.map.source
  let marks := locate tokens braced
  if marks.isEmpty then return #[]
  let mut holes := #[]
  let mut occupied := tokens.foldl (fun ns t => ns.insert t.text) ({} : Std.HashSet String)
  let mut names : Std.HashSet String := {}
  for m in marks do
    let a := tokens[m.start]!
    let name := if m.stop == m.start+2 then s!"{a.line}:{a.column}" else tokens[m.stop-1]!.text
    if names.contains name then throw s!"duplicate hole '{name}'"
    names := names.insert name
    let mut marker := s!"_vive_hole_{holes.size}"
    while occupied.contains marker || occupied.contains (initializerLabel marker) do marker := marker ++ "_"
    occupied := occupied.insert marker
    holes := holes.push (← m.mask doc tokens braced name marker)
  return holes

/-- Ordinary calls commonly contain '?'. Only a cursor inside a marker
    needs discovery and admission of the surrounding draft. -/
def completionSite? (doc : Document) (pos : Lean.Lsp.Position) : Option (Array Hole × Hole) := do
  let row := doc.row (pos.line+1)
  for i in [:row.size-1] do
    let some stop := markerEnd? row i | continue
    let range := doc.span (row[i]!,row[stop-1]!)
    if range.start ≤ pos && pos ≤ range.end then
      let holes ← (discover doc).toOption
      let h ← holes.find? (·.range == range)
      return (holes,h)
  none

structure Draft where
  source : String
  remaining : Array Hole
  edits : Array TextEdit

/-- The scalar solver infers the result of a fresh private recursive helper
    from each use. A frame marker is a branch with no continuation. Neither
    representation leaves the query or goes to an interpreter or emitter. -/
def overlay (doc : Document) (holes : Array Hole) (fills : List (String × String)) : Except String Draft := do
  let mut supplied := Std.HashMap.ofList fills
  if supplied.size != fills.length then throw "duplicate hole completion"
  let mut remaining := #[]
  let mut edits := #[]
  let mut chunks := #[]
  let mut start : String.Pos := 0
  let src := doc.map.source
  for h in holes do
    let change ← if let some text := supplied[h.name]? then do
      supplied := supplied.erase h.name
      let edit : TextEdit := {range := h.range,newText := text}
      edits := edits.push edit
      pure edit
    else do
      remaining := remaining.push h
      pure h.mask
    chunks := chunks.push (src.extract start (Document.offset doc.map change.range.start))
    chunks := chunks.push change.newText
    start := Document.offset doc.map change.range.end
  unless supplied.isEmpty do throw s!"unknown holes {String.intercalate ", " supplied.keys}"
  chunks := chunks.push (src.extract start src.endPos)
  for h in remaining do
    if h.kind == .value then
      chunks := chunks.push ("\n" ++ h.marker ++ "() { return " ++ h.marker ++ "(); }\n")
  return ⟨String.join chunks.toList, remaining, edits⟩

end Vive.Editor.Holes
