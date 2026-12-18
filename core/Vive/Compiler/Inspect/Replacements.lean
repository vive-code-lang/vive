-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Zipped
import Vive.Compiler.Inspect.Difference
import Vive.Source.Module
import Vive.Surface.Document
import Lean.Data.Json

/-! Try source replacements in the exact lexical context of the owning
    indented functions. The result selects candidates for a joint check. -/
namespace Vive.Compiler.Inspect

open Surface.Authoring (Document)

/-- Half-open Unicode scalar offsets in the authored file. -/
structure Replacement where
  file : String
  start : Nat
  stop : Nat
  text : String
  deriving Lean.FromJson, Inhabited

private structure Candidate where
  id : Nat
  original : String
  column : Nat
  text : String

private abbrev ByLine := Std.HashMap Nat (Array Candidate)
private abbrev Plan := Std.HashMap String ByLine

private def lineAt (d : Document) (offset : Nat) : Nat := Id.run do
  let mut first := 0
  let mut last := d.starts.size
  while first+1 < last do
    let middle := (first+last)/2
    if d.starts[middle]! ≤ offset then first := middle else last := middle
  return first

private def prepare (texts : Std.HashMap String String) (edits : Array Replacement) : Except String Plan := do
  let mut docs : Std.HashMap String Document := {}
  let mut plan : Plan := {}
  for (edit,id) in edits.zipIdx do
    unless docs.contains edit.file do
      let some text := texts[edit.file]? | throw s!"no captured source for '{edit.file}'"
      docs := docs.insert edit.file (Document.ofString text)
    let doc := docs[edit.file]!
    if edit.start > edit.stop || edit.stop > doc.characterLength then
      throw s!"replacement {id} is outside '{edit.file}'"
    let i := lineAt doc edit.start
    let original := doc.extractCharacters edit.start edit.stop
    let row : Candidate := ⟨id,original,edit.start-doc.starts[i]!,edit.text⟩
    plan := plan.alter edit.file fun file =>
      some <| (file.getD {}).alter (i+1) fun rows =>
        some ((rows.getD #[]).push row)
  return plan

private inductive Verdict where
  | same | changed
  | diagnosed (kind reason : String) (procedure : Option String)

private def Verdict.accepted : Verdict → Bool
  | .same => true
  | _ => false

private abbrev Reads := Std.HashMap Nat Verdict

structure EditIssue where
  file : String
  line : Nat
  column : Nat
  procedure : Option String
  kind : String
  reason : String
  deriving Lean.ToJson

/-- Use the authored line index even when several procedures expand the same source. -/
private def issues (plans : Plan) (reads : Reads) : List (Nat × EditIssue) := Id.run do
  let mut result := []
  for (file,rows) in plans do
    for (line,edits) in rows do
      for edit in edits do
        let miss := Verdict.diagnosed "unmatched" "No logical function was read at this span." none
        if let .diagnosed kind reason proc := reads.getD edit.id miss then
          result := (edit.id,⟨file,line,edit.column+1,proc,kind,reason⟩) :: result
  return result

private def splice (text : String) (pos width : Nat) (value : String) :=
  text.take pos ++ value ++ text.drop (pos+width)

private def withoutPosition (line : Source.Line) := {line with number := 0,column := 0}

private def renameExit (label : String → String) : Core.Check.Continuation → Core.Check.Continuation
  | .next => .next
  | .propagate => .propagate
  | .otherwise n => .otherwise (label n)
  | .target n => .target (label n)
  | .branch yes no => .branch (label yes) (label no)

private def renameOperands (place label : String → String) : Source.Instruction → Source.Instruction
  | .invoke c =>
    let args := c.binding.operands.map (·.map place)
    .invoke {c with binding := {c.binding with operands := args}, edge := renameExit label c.edge}
  | .supplied c => .supplied {c with label := c.label.map label, args := c.args.map place,
                                     suffix := c.suffix.map label}
  | .text words =>
    let op := words.headD ""
    let targets := Source.Targets.indices words
    .text <| words.zipIdx.map fun (w,i) =>
      if i == 0 then label w
      else if op == "return" || targets.contains i then w
      else match Source.operandRole words i with
        | .selector => w
        | .label => label w
        | .place => label (place w)

/-- In an unlabeled logical body only the local slot spellings and the
    generated jump labels are private. Keep declarations in order and let
    the joint admission compare the checked instructions in that frame. -/
private def normalizeLocals (d : Source.Declaration) : Source.Declaration := Id.run do
  if d.wordArithmetic.isNone || !d.labelPlaces.isEmpty then return d
  let mut names : Std.HashMap String String := {}
  let mut labels : Std.HashMap String String := {}
  for row in d.body do
    if let "locals" :: slots := row.words then
      for slot in slots do
        let n := Text.before slot ':'
        let id := "#slot" ++ toString names.size
        names := (names.insert n id).insert slot (id ++ slot.drop n.length)
    else if let [label] := row.words then
      if label.endsWith ":" then
        let n := label.dropRight 1
        if n.startsWith "_frame" && (n.drop 6).toNat?.isSome then
          let id := "#label" ++ toString labels.size
          labels := (labels.insert n id).insert label (id ++ ":")
  let rename := renameOperands (fun w => names.getD w w) (fun w => labels.getD w w)
  return {d with
    body := d.body.map fun row => {row with content := rename row.content}
    sourceSlots := d.sourceSlots.filter fun (n,_) => !names.contains n}

/-- A fresh read replaces source intervals, private completion names
    and negative lookups. Authored label bindings are compared below. -/
private def declaration (allowLocalRenaming : Bool) (d : Source.Declaration) : Source.Declaration :=
  let d := if allowLocalRenaming then normalizeLocals d else d
  { d with
    header := withoutPosition d.header
    body := d.body.map withoutPosition
    labelPlaces := []
    scopedPlaces? := none
    missingCalls? := none}

/-- An opening may add names to completion at a label. Preserve every
    previously visible name and physical place at that label. -/
private def labelsPreserved (x y : Source.Declaration) :=
  x.labelPlaces.all fun (label,names) =>
    let current := (y.labelPlaces.lookup label).getD []
    names.all fun (n,place) => current.lookup n == some place

def sameDeclaration (x y : Source.Declaration) (allowLocalRenaming := false) :=
  labelsPreserved x y && decide (declaration allowLocalRenaming x = declaration allowLocalRenaming y)

open Surface.Frame.Logical (Header Parameter)

private def frame (p : Parameter) := (p.name,p.ty,p.mode)

private def sameHeader (authored changed : Header) :=
  sameDeclaration authored.declaration changed.declaration &&
  authored.inputs.map frame == changed.inputs.map frame &&
  authored.outputs.map frame == changed.outputs.map frame && authored.failure == changed.failure

private def proposals (plans : Plan) (path : String) (site : Surface.Frame.RowOrigin) :=
  plans[site.file.getD path]?.bind (·[site.number]?)

/-- Apply an authored edit before the row's substitutions. Earlier inputs
    move the edit, later inputs move with it. Its operators stay literal. -/
private def Candidate.project? (edit : Candidate) (site : Surface.Frame.RowOrigin) :
    Option (Candidate × Option Surface.Frame.RowOrigin) := do
  let width := edit.original.length
  let size := edit.text.length
  let resize := width != size && !edit.original.contains '\n' && !edit.text.contains '\n'
  let mut col := edit.column
  let mut changes := []
  for s in site.changes.reverse do
    let mut start := s.start
    if col >= s.start + s.removed then
      col := col - s.removed + s.inserted
    else if col + width ≤ s.start then
      start := s.start - width + size
    else guard (!resize && s.removed == s.inserted)
    if resize then changes := {s with start} :: changes
  let projected := {edit with column := col}
  unless resize do return (projected,none)
  let fragment := site.fragment.map fun scope =>
    let source := splice scope.source edit.column width edit.text
    let tail := (scope.positions.suffix (edit.column + width)).bsize
    let move := fun n => if n ≤ tail then n else n - edit.original.utf8ByteSize + edit.text.utf8ByteSize
    {scope with
      source, positions := .build source
      workerInputs := scope.workerInputs.map move, pending := scope.pending.map move}
  return (projected,some {site.withChanges changes with fragment})

/-- Deindentation removes only a prefix. A generated token can
    carry bindings that cannot be recovered by reading a new header. -/
private def margin? (site : Surface.Frame.RowOrigin) : Option Nat := do
  guard (site.changes.all fun s => s.start == 0 && s.inserted == 0)
  return site.column 1 - 1

private def Candidate.dedent? (edit : Candidate) (margin : Nat) : Option Candidate := do
  if margin == 0 then return edit
  let strip := fun (text : String) => do
    let rows ← (text.splitOn "\n").zipIdx.mapM fun (line,i) => do
      let n := if i == 0 then margin - edit.column else margin
      if i != 0 && line.isEmpty then return line
      let spaces := line.take n
      guard (spaces.length == n && spaces.toList.all Char.isWhitespace)
      return line.drop n
    return "\n".intercalate rows
  return {edit with column := edit.column - margin, original := ← strip edit.original, text := ← strip edit.text}

/-- An unchanged fragment can expand between the header and a field read.
    Match each changed line at its unique authored site in the expanded body. -/
private def Candidate.mapped? (edit : Candidate) (ctx : Source.Bodies.Context) (source : String)
    (base : Nat) (site : Surface.Frame.RowOrigin) : Option String := do
  let before := edit.original.splitOn "\n"
  let after := edit.text.splitOn "\n"
  guard (before.length == after.length)
  let mut changed : Std.HashMap Nat (String × String) := {}
  for ((x,y),n) in (before.zip after).zipIdx do
    if x != y then changed := changed.insert (site.number+n) (x,y)
  let mut found : Std.HashSet Nat := {}
  let mut rows := #[]
  for (line,n) in (source.splitOn "\n").zipIdx do
    let origin := ctx.sites[base+n-1]?.getD {number := base+n}
    let mut text := line
    if origin.file == site.file then
      if let some (x,y) := changed[origin.number]? then
        guard (!found.contains origin.number && margin? origin == margin? site)
        let i := if origin.number == site.number then edit.column else 0
        guard (i <= line.length && (line.drop i).startsWith x)
        text := splice line i x.length y
        found := found.insert origin.number
    rows := rows.push text
  guard (found.size == changed.size)
  return "\n".intercalate rows.toList

private abbrev HeaderReader := Source.Rows.Row → Except String Header

/-- Capture just the lexical choices used to interpret this header. Keeping
    earlier procedure maps in the closure would copy them on each insertion. -/
private def reader (ctx : Source.Headers.Context) (s : Source.Headers.Scope) : HeaderReader :=
  let names : Source.Headers.Scope := {toSettings := s.toSettings, signatures := s.signatures}
  fun row => do
    let (_, .logical h) ← ctx.logical names row | throw "Expected a logical function header."
    return h

private def readers (ctx : Source.Bodies.Context) (inputs : Option Source.ReaderInputs)
    (prepared : Source.FrameSource) (source : String) (plans : Plan) : Except String (Std.HashMap Nat HeaderReader) := do
  let some inputs := inputs | return {}
  let requested := fun n (h : Header) => Id.run do
    for i in [n:n+h.trailing+1] do
      if (proposals plans ctx.path (ctx.sites[i-1]?.getD {number := i})).isSome then return true
    return false
  unless ctx.headers.toList.any (fun (n,h) => requested n h) do return {}
  let bindings := inputs.bindings ctx.path
  let bindings := prepared.expansion.elim bindings bindings.expanded
  let imported := inputs.imports.getD ctx.path {}
  let headers : Source.Headers.Context := {
    bindings with file := ctx.file, exportedOnly := false, locate := id, imported }
  let (_,parsers) ← Source.Rows.foldM source (fun row (state,parsers) => do
    let (state,skip) ← headers.step row state
    let parsers := if ctx.headers[row.number]?.any (requested row.number) then
        parsers.insert row.number (reader headers state.scope)
      else parsers
    return ((state,parsers),skip)) {} (headers.initial,({} : Std.HashMap Nat HeaderReader))
  return parsers

private def headerDifference (a b : Header) : String :=
  let slots := fun (ps : List Parameter) => ps.map fun p => s!"{p.mode} {p.name}:{p.ty}".trim
  if a.inputs.map frame != b.inputs.map frame then
    s!"Inputs differ ({changedWord (slots a.inputs) (slots b.inputs)})."
  else if a.outputs.map frame != b.outputs.map frame then
    s!"Results differ ({changedWord (slots a.outputs) (slots b.outputs)})."
  else if a.failure != b.failure then
    s!"Refusal places differ ({changedWord a.failure b.failure})."
  else s!"Headers differ ({changedWord a.declaration.header.words b.declaration.header.words})."

/-- Compare the normalized rows only after a trial has failed. -/
private def difference (before after : Array Source.Declaration) : String × String := Id.run do
  if before.size != after.size then
    return ("declaration", "The number of lowered declarations changed.")
  for (x,y) in before.zip after do
    for i in [:max x.body.size y.body.size] do
      let a := x.body[i]?
      let b := y.body[i]?
      if decide (a = b) then continue
      let old := (a.map (·.words)).getD []
      let new := (b.map (·.words)).getD []
      if old.head? == some "locals" || new.head? == some "locals" then
        return ("locals", s!"Local slots differ ({changedWord old new}). Check their names, types and order.")
      return ("instruction", s!"Lowered body row {i+1} differs ({changedWord old new}).")
  return ("declaration", "The lowered declaration or its bindings changed.")

private def Reads.trial (reads : Reads) (ctx : Source.Bodies.Context) (state : Source.Bodies.State)
    (row : Source.Rows.Row) (authored : Surface.Frame.Logical.Header) (original : Array Source.Declaration)
    (plans : Plan) (parser : Option HeaderReader)
    (allowLocalRenaming explain : Bool) : Reads := Id.run do
  if original.isEmpty then return reads
  let stop := Source.Rows.bodyEnd row.slice.str (row.through authored.trailing).after
  let source := row.slice.str.extract row.slice.startPos ⟨stop.byte⟩
  let doc := Document.ofString source
  let shape := declaration allowLocalRenaming
  let before := original.map shape
  let mut reads := reads
  let reject := fun kind reason =>
    if explain then Verdict.diagnosed kind reason (authored.declaration.procedure.map (·.name)) else .changed
  -- A parser position here indexes the expanded text. Report the proposal's authored site.
  let refused := fun msg =>
    if explain then
      let reason := (Surface.Frame.LocatedMessage.read ctx.file msg).map (·.2.2)
      reject "reader" (reason.getD msg)
    else Verdict.changed
  for i in [:doc.starts.size] do
    if doc.starts[i]! == doc.characterLength then break
    let pos := row.number + i
    let site := ctx.sites[pos-1]?.getD {number := pos}
    let some candidates := proposals plans ctx.path site | continue
    for edit in candidates do
      if !(reads.getD edit.id .same).accepted then continue
      let verdict := Id.run do
        let margin := margin? site
        if i == 0 && margin.isNone then
          return reject "mapping" "Expansion changed the header. Check this edit in the full package."
        let projected := match margin with
          | some n => (edit.dedent? n).map fun e => (e,none)
          | none => edit.project? site
        let some (edit,revised?) := projected |
          return reject "mapping" (if margin.isSome then "Keep the group's indentation on each line."
            else "Expansion replaced part of the span. Try editing the literal text around it.")
        let start := doc.starts[i]! + edit.column
        let stop := start + edit.original.length
        let endOfRow := doc.starts[i+1]?.getD (doc.characterLength+1)
        let src := if start < endOfRow && stop ≤ doc.characterLength && doc.extractCharacters start stop == edit.original then
            some (splice source start edit.original.length edit.text)
          else if i == 0 then edit.mapped? ctx source row.number site else none
        let some src := src |
          return reject "mapping" "Cannot locate the original span in this expansion. Try smaller spans."
        let src ← match Source.Comments.read ctx.path src with
          | .ok src => pure src
          | .error msg => return refused msg
        let row' := ({number := row.number-1} : Source.Rows.Cursor).row src
        let mut header := authored
        if i ≤ authored.trailing then
          let some parse := parser | return reject "header" "No reader for this header."
          let changed ← match parse row' with
            | .ok h => pure h
            | .error msg => return refused msg
          if !sameHeader authored changed then
            return if explain then reject "header" (headerDifference authored changed) else .changed
          header := changed
        if (Source.Rows.bodyEnd src (row'.through header.trailing).after).byte < src.utf8ByteSize then
          return reject "scope" "Keep the replacement inside one logical function."
        let first := pos-1
        let removed := (edit.original.splitOn "\n").length
        let added := (edit.text.splitOn "\n").length
        let update := fun sites => {ctx with sites, lexical := ctx.raw.forBody sites}
        let trial := if let some revised := revised? then update (ctx.sites.set! first revised)
          else if ctx.sites.isEmpty || removed == added then ctx else
            update (ctx.sites.extract 0 first ++ Array.replicate added site ++ ctx.sites.extract (first+removed) ctx.sites.size)
        let current ← match trial.logical row' state header with
          | .error msg => return refused msg
          | .ok (s,_) => pure s.blocks.result.declarations
        let after := current.map shape
        unless decide (after = before) do
          unless explain do return Verdict.changed
          let (kind,reason) := difference before after
          return reject kind reason
        unless Analysis.Zipped.allArray original current labelsPreserved do
          return reject "labels" "Preserve the visible names and their places at authored labels."
        return Verdict.same
      reads := reads.insert edit.id verdict
  return reads

private def readFile (path source : String) (imports : Source.FrameInterface) (prepared : Source.FrameSource)
    (plans : Plan) (inputs : Option Source.ReaderInputs) (allowLocalRenaming explain : Bool) : Except String Reads := do
  if !plans.contains path && !prepared.expansion.any (fun e => e.sites.any (fun s => s.file.any plans.contains)) then return {}
  let inputText := prepared.expansion.map (·.source) |>.getD source
  let ctx := Source.bodyContext (some path) imports prepared
  let parsers ← readers ctx inputs prepared inputText plans
  let initial : Source.Bodies.State := {blocks := {result := {file := some path}}}
  let (_,reads) ← Source.Rows.foldM inputText (fun row (state,reads) => do
    let (after,skip) ← ctx.step row state
    let reads := match prepared.headers[row.number]? with
      | some h => reads.trial ctx state row h after.blocks.result.declarations plans parsers[row.number]? allowLocalRenaming explain
      | none => reads
    -- Each trial consumes one group. Retain the lexical scope and helper
    -- names without copying earlier declarations into every candidate.
    let scope := {after with blocks.result.declarations := #[]}
    return ((scope,reads),skip)) {} (initial,({} : Reads))
  return reads

/-- Return one verdict per proposal, merging all uses of an authored span.
    File aliases connect exported template locations to captured disk paths. -/
def readReplacements (files : Source.Files) (texts : Std.HashMap String String) (edits : Array Replacement)
    (aliases : List (String × String) := []) (allowLocalRenaming explain := false) :
    Except String (Array (Option Bool) × List (Nat × EditIssue)) := do
  let mut plans ← prepare texts edits
  let sources := if explain then plans else {}
  for (label,path) in aliases do
    if let some candidates := plans[path]? then plans := plans.insert label candidates
  let mut tasks := #[]
  for (path,src) in files.texts do
    let some prepared := files.preparedFrames[path]? | continue
    let imports := files.frameImports.getD path {}
    tasks := tasks.push (Task.spawn fun _ => readFile path src imports prepared plans files.readerInputs? allowLocalRenaming explain)
  let mut reads : Reads := {}
  for t in tasks do
    for (id,verdict) in ← t.get do
      if (reads.getD id .same).accepted then reads := reads.insert id verdict
  let trials := edits.mapIdx fun i _ => reads[i]?.map (·.accepted)
  return (trials, if explain then issues sources reads else [])

/-- Select the leftmost matching spans. Proposal order breaks ties at the same
    start offset. Build each resulting file in one sweep of its captured text. -/
def selectReplacements (texts : Std.HashMap String String) (edits : Array Replacement) (reads : Array (Option Bool)) :
    Array Nat × Std.HashMap String String := Id.run do
  let mut ids := #[]
  let mut files : Std.HashMap String (Array Nat) := {}
  for (e,id) in edits.zipIdx do
    if reads[id]! == some true then files := files.alter e.file (fun xs => some ((xs.getD #[]).push id))
  let mut overlay := texts
  let less := fun i j =>
    let x := edits[i]!.start
    let y := edits[j]!.start
    x < y || (x == y && i < j)
  for (file,indices) in files do
    let doc := Document.ofString texts[file]!
    let mut pos := 0
    let mut last : Option Nat := none
    let mut src := ""
    for i in indices.qsort less do
      let e := edits[i]!
      if e.start < pos || last == some e.start then continue
      src := src ++ doc.extractCharacters pos e.start ++ e.text
      pos := e.stop
      last := some e.start
      ids := ids.push i
    overlay := overlay.insert file (src ++ doc.extractCharacters pos doc.characterLength)
  return (ids.qsort (· < ·),overlay)

end Vive.Compiler.Inspect
