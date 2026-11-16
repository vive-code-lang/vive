-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frontend
import Vive.Surface.Framed

namespace Vive.Source

private def parseCore (source : String) (file : Option String := none) : Except String Module := do
  let path := file.getD "<source>"
  let mut result : Module := { file }
  let mut current : Option Declaration := none
  let mut pos : String.Pos := 0
  let mut number := 0
  let mut structured : Array (Nat × Option String × Nat × String) := #[]
  while !source.atEnd pos do
    let lineStart := pos
    let stop : String.Pos := ⟨lineEnd source pos.byteIdx⟩
    pos := ⟨stop.byteIdx + 1⟩
    number := number+1
    let slice : Substring := ⟨source,lineStart,stop⟩
    if let some decl := current then
      if decl.procedure.isSome && decl.body.isEmpty && (slice.trimLeft.dropPrefix? "surface ".toSubstring).isSome then
        let dest ← match lineTokens slice with
          | ["surface","{"] => pure none
          | ["surface","->",n,"{"] => pure (some n)
          | _ => decl.header.problem "expected surface { or surface -> place {"
        let firstLine := number
        let start := pos
        let mut bodyEnd := pos
        let mut closed := false
        while !source.atEnd pos do
          bodyEnd := pos
          let boundary : String.Pos := ⟨lineEnd source pos.byteIdx⟩
          pos := ⟨boundary.byteIdx + 1⟩
          number := number+1
          let line : Substring := ⟨source,bodyEnd,boundary⟩
          if line.trim == "end".toSubstring then
            closed := true
            break
        unless closed do decl.header.problem "unterminated Surface procedure"
        let body := "{\n" ++ source.extract start ⟨bodyEnd.byteIdx-1⟩
        structured := structured.push (result.declarations.size,dest,firstLine,body)
        result := { result with declarations := result.declarations.push decl }
        current := none
        continue
    let words := if current.any (fun d => d.words.head? == some "asm") && slice.trimLeft.front == '|' then
      ["|", ((slice.trimLeft.drop 1).trimLeft).toString]
    else lineTokens slice
    if words.isEmpty then continue
    let line := { number, words, file : Line }
    if let some d := current then
      if words == ["end"] then
        result := { result with declarations := result.declarations.push d }
        current := none
      else current := some { d with body := d.body.push line }
    else
      let d : Declaration := { header := line }
      match d.words with
      | "proc" :: name :: raw =>
        let cold := raw.head? == some "cold"
        let signature := if cold then raw.drop 1 else raw
        let frame ← (Signature.parse signature).mapError fun e => s!"{line.location}: {name}: {e}"
        current := some {d with procedure := some ⟨name, frame, cold⟩}
      | "frame" :: _ | "table" :: _ | "asm" :: _ => current := some d
      | _ => result := { result with declarations := result.declarations.push d }
  if let some d := current then
    let kind := if d.words.head? == some "proc" then "procedure" else d.words.head!
    d.header.problem s!"{kind} '{d.words[1]?.getD ""}' has no 'end'"
  if !structured.isEmpty then
    result := {result with declarations := ← Surface.lowerFramedBodies path file result.declarations structured}
  return result

private def readAt (path : System.FilePath) (site : Option String) (action : IO α) : IO α := do
  try action catch e =>
    throw <| IO.userError ((site.map (· ++ ": ") |>.getD "") ++ s!"cannot load {path}: {e}")

abbrev Texts := List (String × String)

structure Files where
  texts : Texts := []
  dependencies : Std.HashMap String (List String) := {}
  /-- A logical Surface import closure elaborates into its owning physical Core module. -/
  surfaceModules : Std.HashMap String Module := {}
  surfaceCaptures : Std.HashMap String Surface.ModuleCapture := {}
  lexicalTexts : Std.HashMap String String := {}

/-- Include lexical dependencies once without treating them as independently linked Core modules. -/
def Files.sourceTexts (files : Files) : Texts := Id.run do
  if files.lexicalTexts.isEmpty then return files.texts
  let mut seen := Std.HashSet.ofList (files.texts.map Prod.fst)
  let mut extra := []
  for (root,_) in files.texts do
    let some capture := files.surfaceCaptures[root]? | continue
    for (_,path) in capture.logicalFiles do
      unless seen.contains path do
        extra := (path,files.lexicalTexts.get! path) :: extra
        seen := seen.insert path
  return files.texts ++ extra.reverse

/-- Rebuild tracking includes symlink names as well as their current physical destinations. -/
def Files.sourcePaths (files : Files) : Array String := Id.run do
  let mut paths := #[]
  for (root,_) in files.texts do
    paths := paths.push root
    let some capture := files.surfaceCaptures[root]? | continue
    let dir := (System.FilePath.mk root).parent.getD "."
    for (label,path) in capture.logicalFiles do
      paths := paths.push path
      let logical := (dir / label).toString
      if logical != path then paths := paths.push logical
  return paths

/-- Build-selected implementations retain their own canonical origin and import directory. -/
abbrev Implementations := Std.HashMap String String

private def implementation (choices : Implementations) (path : System.FilePath) : System.FilePath :=
  (choices[path.toString]?).elim path System.FilePath.mk

private structure Snapshot extends Files where
  seen : Std.HashSet String := {}

private def isSurface (text : String) := Id.run do
  let mut pos : String.Pos := 0
  while !text.atEnd pos do
    let c := text.get pos
    let next := text.next pos
    if c.isWhitespace then pos := next
    else if c == '#' || (c == '/' && text.get next == '/') then
      pos := ⟨lineEnd text next.byteIdx⟩
    else if c == '/' && text.get next == '*' then
      pos := text.next next
      while !text.atEnd pos && !(text.get pos == '*' && text.get (text.next pos) == '/') do pos := text.next pos
      if text.atEnd pos then return true
      pos := text.next (text.next pos)
    else
      let start := pos
      while !text.atEnd pos && (text.get pos).isAlpha do pos := text.next pos
      return text.extract start pos == "module" && !(text.get pos).isDigit && text.get pos != '_'
  return false

private def lowerGraph (graph : Surface.ModuleGraph) : Except String Module := do
  let entry := graph.modules[0]!
  let p ← Surface.Frontend.admit graph
  let linked := p.linked
  let mut used : Std.HashSet String := {}
  for (name,origin) in linked.origins do
    if origin.moduleName == graph.root then used := used.insert name
  let mut layouts := {}
  let mut serial := 0
  for f in p.checked.functions do
    let name := f.decl.name.text
    let some origin := linked.origins[name]? | throw s!"unknown source origin for '{name}'"
    let mut symbol := name
    let localMember := origin.moduleName == graph.root
    if !localMember then
      repeat
        symbol := s!"surface_link_{serial}"
        serial := serial+1
        unless used.contains symbol do break
      used := used.insert symbol
    layouts := layouts.insert name (Surface.defaultLayout p.checked.types f symbol (!(localMember && origin.public)))
  let groups ← p.lowerUnits layouts
  let paths := Std.HashMap.ofList (graph.modules.toList.map fun m => (m.label,m.path))
  let mut declarations := #[]
  for (label,group) in groups do
    let path := paths.getD label label
    let locate := fun (line : Line) => {line with file := some path}
    for d in group do declarations := declarations.push {d with header := locate d.header, body := d.body.map locate}
  return {file := some entry.path, declarations}

/-- The pure reader handles standalone text and replay snapshots. File loading also
    supplies all lexical imports captured by the filesystem reader. -/
def parse (source : String) (file : Option String := none) : Except String Module := do
  if isSurface source then
    let path := file.getD "<source>"
    let parsed ← Surface.parseModule path source
    return ← lowerGraph (Surface.ModuleGraph.single path source parsed)
  parseCore source file

private partial def visit (path : System.FilePath) (input : Snapshot) (supplied : Std.HashMap String String) (choices : Implementations)
    (site : Option String := none) : IO Snapshot := do
  if input.seen.contains path.toString then return input
  let source ← match supplied[path.toString]? with
    | some text => pure text
    | none => readAt path site do
      let data ← readRegularFile path
      let some text := String.fromUTF8? data | throw (IO.userError "source must be UTF-8")
      pure text
  let mut input := { input with seen := input.seen.insert path.toString, texts := (path.toString, source) :: input.texts }
  if isSurface source then
    let graph ← Surface.ModuleGraph.load path none (supplied.insert path.toString source)
    let m ← IO.ofExcept (lowerGraph graph)
    let mut docs := input.lexicalTexts
    for u in graph.modules.extract 1 graph.modules.size do docs := docs.insert u.path u.source
    return {input with lexicalTexts := docs, surfaceModules := input.surfaceModules.insert path.toString m,
                       surfaceCaptures := input.surfaceCaptures.insert path.toString graph.capture}
  let mut start : String.Pos := 0
  let mut number := 1
  while !source.atEnd start do
    let stop : String.Pos := ⟨lineEnd source start.byteIdx⟩
    let line : Substring := ⟨source, start, stop⟩
    if (line.trimLeft.dropPrefix? "import".toSubstring).isSome then
      if let ["import", dep] := lineTokens line then
        if dep.endsWith ".vive" || dep.contains '/' then
          let target := (path.parent.getD ".") / dep
          let atLine := some s!"{path}:{number}"
          let child := implementation choices (← readAt target atLine (IO.FS.realPath target))
          let deps := input.dependencies.alter path.toString (fun edges => some (child.toString :: edges.getD []))
          input := {input with dependencies := deps}
          input ← visit child input supplied choices atLine
    if source.atEnd stop then break
    start := source.next stop
    number := number + 1
  return input

/-- Keep canonical origins and source order, even around an import cycle. -/
def loadRoots (paths : List System.FilePath) (supplied : Texts := []) (choices : Implementations := {}) : IO Files := do
  let overlay := Std.HashMap.ofList supplied.reverse
  let mut snapshot : Snapshot := {}
  for path in paths do
    let path ← readAt path none (IO.FS.realPath path)
    snapshot ← visit (implementation choices path) snapshot overlay choices
  return {snapshot.toFiles with texts := snapshot.texts.reverse}

def load (path : System.FilePath) (supplied : Texts := []) (choices : Implementations := {}) :=
  loadRoots [path] supplied choices

/-- Re-admit captured Surface files against their original lexical import maps. No filesystem
    lookup is needed, even if a dependency used a symlink or the sources have since moved. -/
def Files.restore (files : Files) (captures : Array (String × Surface.ModuleCapture)) : Except String Files := do
  if captures.isEmpty then return files
  let mut docs := files.lexicalTexts
  for (p,t) in files.texts do docs := docs.insert p t
  let mut result := files
  for (root,c) in captures do
    let m ← lowerGraph (← Surface.ModuleGraph.restore c docs)
    result := {result with surfaceModules := result.surfaceModules.insert root m,
                           surfaceCaptures := result.surfaceCaptures.insert root c}
  return result

/-- Preserve logical package origins when relabeling an already admitted module. -/
def Files.moduleAt (files : Files) (path text : String) (origin : Option String := none) : Except String Module := do
  let label := origin.getD path
  let m ← match files.surfaceModules[path]? with
    | some m =>
      let locate := fun (l : Line) => if l.file == some path then {l with file := some label} else l
      pure {m with file := some label, declarations := m.declarations.map fun d =>
        {d with header := locate d.header, body := d.body.map locate}}
    | none => parse text (some label)
  return {m with dependencies := files.dependencies[path]?.getD []}

def Files.modules (files : Files) : Except String (List Module) :=
  match files.texts with
  | [] => pure []
  | [(path,text)] => return [← files.moduleAt path text]
  | (path,text)::rest =>
    let tasks := rest.map fun (p,t) => Task.spawn fun _ => files.moduleAt p t
    return (← files.moduleAt path text) :: (← tasks.mapM (·.get))

end Vive.Source
