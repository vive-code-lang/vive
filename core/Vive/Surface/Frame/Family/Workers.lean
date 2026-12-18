-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.AssemblyText
import Vive.Surface.Frame.Logical.Traversal
import Vive.Source.Rows.Indented
import Vive.Source.Rows.Schema
import Vive.Source.HeaderKinds
import Vive.Source.Headers.CoreBody
import Vive.Surface.Frame.Family.Cells
import Vive.Surface.Frame.SourcePositions
import Vive.Surface.Frame.LocalSyntax

/-! Locate literal instructions and worker roles before expanding syntax inputs or static rows. -/
namespace Vive.Surface.Frame

/-- A statement match introduces arms at its children's column. Static
    directives are transparent. A value match keeps its expressions. -/
private def armSite (ts : Array Token) (next : Option Token) (arms : List Nat) :=
  let first := ts[0]!
  let live := arms.dropWhile (· > first.column)
  let arm := live.head? == some first.column
  let inner := if first.text == "match" || arm && first.text == "static" then
    next.elim live (fun t => t.column :: live) else live
  (if arm then Logical.Layout.Line.arrow ts .arm else none,inner)

/-- Group an initializer and its interpolated names once for lexical discovery. -/
def FragmentLocals.logicalRows (body : Array String) : Array (Array Token) := Id.run do
  let mut rows := #[]
  let mut pending := #[]
  let mut scope := Source.AssemblyText.Scope.start false
  for i in [:body.size] do
    scope := scope.next body[i]!.toSubstring
    let .ok tokens := lex "" body[i]! (i+1) | continue
    let row := if pending.isEmpty then tokens else pending ++ tokens
    if scope.depth == 0 then
      if row.size > 1 then rows := rows.push (rowTemplate row)
      pending := #[]
    else pending := row.pop
  if rows.any (fun ts => ts[0]!.text == "match") then
    let mut arms := []
    for j in [:rows.size] do
      let (arrow?,inner) := armSite rows[j]! (rows[j+1]?.map (·[0]!)) arms
      arms := inner
      if let some i := arrow? then
        rows := rows.modify j fun ts => ts.modify i fun t => {t with role := .intrinsic}
  return rows

/-- A fixed role or marker keeps its byte distance from the end of
    its row. An inherited role depends on a selected signature. -/
structure WorkerRow where
  fixed : List Nat := []
  destinations : List Nat := []
  inherited : List (String × Nat) := []
  instruction : Bool := false
  schema? : Option Source.Rows.Schema.Shape := none

abbrev WorkerSites := Array WorkerRow

namespace WorkerSites

private def hostVerbs := ["field", "len", "get"]

/-- A host instruction has an unmarked destination followed by an input. -/
private def hostStatement (ts : Array Token) (i : Nat) :=
  hostVerbs.contains ts[i]!.text &&
    let dst := if ts[i+1]?.any (·.text == "(") then i+2 else i+1
    dst+1 < ts.size && !transferWord ts[dst]!.text && Logical.Calls.symbol ts dst &&
      ts[dst+1]!.text != ")"

private def commands (ts : Array Token) (arrow? : Option Nat) :=
  let start := (arrow? <|> Logical.callMarker? ts .statement).elim 0 (·+1)
  let heads := if start >= ts.size then [] else
    Logical.Calls.statement ts start ts.size none :: (Logical.Calls.testHead? ts start).toList
  heads.filter (hostStatement ts)

/-- Keep the same instruction roles when a static directive selects
    only part of a body, such as the arms below a match. -/
def instructions (outer : Bool) (ts : Array Token) : Array Bool := Id.run do
  unless outer && ts.any (·.text == "static") && ts.any (fun t => t.text == "match" || hostVerbs.contains t.text) do return #[]
  let mut out := #[]
  let mut arms := []
  let mut last := 0
  for first in [:ts.size-1] do
    if first != last then continue
    last := Logical.Rows.stop ts first
    let row := ts.extract first last
    let (arrow?,inner) := armSite row ts[last]? arms
    arms := inner
    for i in arrow?.toList ++ commands row arrow? do
      if out.isEmpty then out := Array.replicate ts.size false
      out := out.set! (first+i) true
  return out

/-- A nested call or array can contain a selection arrow. Only
    a leading arm arrow can replace the worker's indented body. -/
private def nestedWorker (ts next : Array Token) : Bool := Id.run do
  if next[0]!.column ≤ ts[0]!.column then return false
  let mut depth := 0
  for t in next do
    if depth == 0 && (t.text matches "=>" | ":=") then return t.text == ":="
    depth := Source.Rows.listDepth depth t.text
  return true

private structure Head where
  start : Nat
  roles : Std.HashSet String
  types : Std.HashSet Nat
  inherits : Bool

/-- The declaration opens the worker. An argument can still select its
    interface and the inherited names available in the body. -/
private def workerHead? (candidate : String → Bool) (ts : Array Token) (next : Option (Array Token)) : Option Head := do
  let op ← ts.findIdx? (·.text == ":=")
  guard (Logical.Layout.Line.functionHead ts (op+1))
  let head := if ts[op+1]!.text == "move" then op+2 else op+1
  let ⟨names,types,inherits,_⟩ ← Logical.workerHeader? ts head (next.any (nestedWorker ts))
  let roles := (names.map (fun t => Source.memberName t.text)).filter candidate
  return ⟨head,.ofList roles,.ofList types,inherits⟩

@[inline] private def update (sites : WorkerSites) (n : Nat) (f : WorkerRow → WorkerRow) : WorkerSites := Id.run do
  let mut sites := sites
  while sites.size < n do sites := sites.push {}
  return sites.modify (n-1) f

private def keep (sites : WorkerSites) (body : Array String) (n col : Nat) :=
  let distance := (body[n-1]!.toSubstring.drop (col-1)).bsize
  update sites n fun r => {r with fixed := distance :: r.fixed}

/-- The slot reader receives one spelling. A hyphen can separate
    several identifiers inside that same instruction. -/
private def keepWord (sites : WorkerSites) (body : Array String) (ts : Array Token) (n col : Nat) (word : String) :=
  if word == "!{spawn}" then keep sites body n (col+2) else
    let sites := keep sites body n col
    if !word.contains '-' || word.length < 3 then sites else
      let stop := col + (word.takeWhile (· != '[')).length
      ts.foldl (init := sites) fun marks t =>
        if t.line == n && col < t.column && t.column < stop then keep marks body n t.column else marks

/-- A spawn bound is a literal suffix of a callable header. The
    expression after the arrow can negate a supplied value. -/
private def spawnName? (ts : Array Token) : Option (Nat × Nat) := Id.run do
  unless ts.any (·.text == "!") do return none
  let mut depth := 0
  for i in [:ts.size] do
    let word := ts[i]!.text
    if depth == 0 then
      if word matches "=>" | ":=" | "=" then return none
      if word == "!" then
        let open_ := ts[i+1]!
        if open_.text == "{spawn}" then return some (open_.line,open_.column+1)
        if open_.text == "{" && ts[i+2]?.any (·.text == "spawn") && ts[i+3]?.any (·.text == "}") then
          let name := ts[i+2]!
          return some (name.line,name.column)
    depth := Source.Rows.listDepth depth word
  return none

/-- The raw clause reader uses words on the entire continued row.
    Its marker sites still refer to the individual physical lines. -/
private def rawSites (sites : WorkerSites) (body : Array String) (ts : Array Token) (active : Bool) :
    WorkerSites × Bool := Id.run do
  let first := ts[0]!
  -- The first word is the only name this row can consume as grammar.
  -- Labels, continuation clauses and control rows need the full plan.
  if active && !(first.text matches "end" | "return" | "stage" | "match" | "dispatch" | "taildispatch") &&
      !ts.any (fun t => t.text == "else" || t.text == ":" || t.text == "-") then
    let distance := (body[first.line-1]!.toSubstring.drop (first.column-1)).bsize
    let sites := update sites first.line fun r => {r with fixed := [distance],instruction := true}
    return (sites,true)
  let head := Source.Headers.Head.read body[first.line-1]!.toSubstring.trimLeft
  let single := Source.RowHead.anyWord head.bare ["method","extern","asm"]
  let sites := if !active && (single || head.fn || head.proc || Source.Bodies.isSignatureDeclaration head.source ||
      Source.RowHead.startsWord head.bare "ambient") then
    (spawnName? ts).elim sites (fun (n,col) => keep sites body n col) else sites
  if !active && !single then
    if !head.proc && !head.fn then return (sites,false)
    if let some marker := Source.Headers.coreBody? ts then
      let t := ts[marker.first+1]!
      return (keep sites body t.line t.column,true)
    unless head.proc do return (sites,false)
  let last := ts.back!.line
  let grouped := first.line != last
  let raw := if grouped then "\n".intercalate (body.extract (first.line-1) last).toList else body[first.line-1]!
  let row : Source.Rows.Row := ⟨first.line,raw.toSubstring⟩
  let words := Source.lineTokens row.slice
  if !active && single && !words.contains "proc" && !words.contains "method" then return (sites,false)
  if !active && !single && Source.structuredSlots words then return (sites,false)
  let plan := if active then Source.Rows.Physical.instruction words else Source.Rows.Physical.contract words
  let sites := if active then update sites first.line fun r => {r with instruction := true} else sites
  let marked := Source.Rows.foldWords (m := Id) row plan.words grouped sites fun slots i ln col word =>
    if plan.part i word matches .keyword | .opcode then keepWord slots body ts ln col word else slots
  return (marked, if active then words != ["end"] else !single)

private abbrev Scope := Option (Nat × Source.Rows.Schema.Form)

private def schemaSites (sites : WorkerSites) (body : Array String) (ts : Array Token) (scope : Scope) :
    WorkerSites × Scope := Id.run do
  let first := ts[0]!
  let text := body[first.line-1]!
  let scope := scope.filter (fun slot => slot.1 < first.column)
  if let some (_, .operand) := scope then
    let mut sites := sites
    for n in [first.line:ts.back!.line+1] do
      sites := update sites n fun row => {row with schema? := some ⟨.operand,false⟩}
    return (sites,scope)
  if scope.isNone && !Source.Rows.Schema.candidate ts then return (sites,none)
  let words := Source.tokens text
  let kind? := if scope.isNone then Source.Rows.Schema.heading? words else none
  if scope.isNone && kind?.isNone then return (sites,none)
  let (form,next) := match scope with
    | some (margin,form) => (form,if form matches .columns _ then some (margin,Source.Rows.Schema.Form.operand) else scope)
    | none => (Source.Rows.Schema.Form.heading,(kind?.bind (Source.Rows.Schema.body? · words)).map (first.column,·))
  let mut sites := sites
  let mut form := form
  for n in [first.line:ts.back!.line+1] do
    let raw := body[n-1]!
    let words := if first.line == n then words else Source.tokens raw
    let roles := Source.Rows.Schema.roles form words
    let shape := Source.Rows.Schema.Shape.mk form (Source.Rows.Schema.annotated words roles)
    sites := update sites n fun s => {s with schema? := some shape}
    sites := Source.Rows.foldWords (m := Id) ⟨n,raw.toSubstring⟩ words false sites fun slots i ln col word =>
      if (roles[i]? matches some .keyword) || Source.Rows.Schema.localField form words i word then keepWord slots body ts ln col word else slots
    if n != ts.back!.line then form := Source.Rows.Schema.continuation form words
  return (sites,next)

private def opensBody (row : Substring) :=
  let h := Source.Headers.Head.read row
  h.fn || h.proc || Source.RowHead.startsWord h.bare "fragment"

def collect (statements : Bool) (candidate : String → Bool) (body : Array String)
    (rows : Array (Array Token)) : WorkerSites := Id.run do
  let mut sites := #[]
  let mut line : (text : String) × SourcePositions text := ⟨"",none⟩
  let mut active := false
  let mut stack : List (Nat × Head) := []
  let host := hostVerbs.any candidate
  let mut scope : Scope := none
  let mut procedure := if statements then some 0 else none
  for j in [:rows.size] do
    let ts := rows[j]!
    let first := ts[0]!
    if let some (margin,.literal) := scope then
      if margin < first.column then continue
      scope := none
    if active || ["method","proc","fn","pub","asm","extern","signature","ambient"].contains first.text then
      let (marked,next) := rawSites sites body ts active
      sites := marked
      active := next
    if first.text == "tabulate" && ts[1]?.any (fun t => placeWord t.text || Family.bracedName t.text) then
      sites := update sites first.line fun w => {w with instruction := true}
    if host then
      unless procedure.any (· < first.column) do
        procedure := if opensBody body[first.line-1]!.toSubstring.trimLeft then some first.column else none
      if procedure.isSome then
        for i in commands ts (statementArrow? ts) do
          if candidate ts[i]!.text then
            sites := keep sites body ts[i]!.line ts[i]!.column
    if procedure.isSome then
      for i in localLabels ts do
        let t := ts[i]!
        if candidate (Source.memberName t.text) then
          let text := body[t.line-1]!
          if text != line.1 then line := ⟨text,SourcePositions.build text⟩
          let distance := (line.2.suffix (t.column-1)).bsize
          sites := update sites t.line fun r => {r with destinations := distance :: r.destinations}
    if !active && procedure.isNone then
      let (marked,next) := schemaSites sites body ts scope
      sites := marked
      scope := next
    stack := stack.dropWhile (·.1 >= first.column)
    let worker := if ts.any (·.text == "fn") then workerHead? candidate ts rows[j+1]? else none
    if stack.isEmpty && !worker.any (fun w => w.inherits || !w.roles.isEmpty) then continue
    for i in [:ts.size] do
      if let some w := worker then
        if i == w.start+1 && (w.inherits || !w.roles.isEmpty) then stack := (first.column,w) :: stack
        if w.types.contains i then continue
      let t := ts[i]!
      let name := Source.memberName t.text
      for (_,w) in stack do
        let written := t.text == ".." || w.roles.contains name
        if written || w.inherits && candidate name then
          let text := body[t.line-1]!
          if text != line.1 then line := ⟨text,SourcePositions.build text⟩
          let remaining := (line.2.suffix (t.column-1)).bsize
          sites := update sites t.line fun r =>
            if written then {r with fixed := remaining :: r.fixed}
            else {r with inherited := (Family.bindingName t.text,remaining) :: r.inherited}
  return sites

private def marker (row : String) (a b : Char) (i : Nat) : Bool :=
  if h : i+1 < row.utf8ByteSize then
    row.getUtf8Byte i (by omega) == Lexer.ascii a && row.getUtf8Byte (i+1) h == Lexer.ascii b ||
      marker row a b (i+1)
  else false
termination_by row.utf8ByteSize - i

/-- Declaration templates can acquire columns in a nested selection. -/
def declarations (body : Array String) : WorkerSites :=
  if body.any (fun row =>
      let left := row.toSubstring.trimLeft
      let word := (left.takeWhile Char.isAlpha).toString
      body.size > 1 && ((word matches "let" | "using" | "edit" | "tabulate") || marker row ':' '=' 0) ||
      hostVerbs.contains word || ("until" :: Logical.Layout.Line.controls).contains word ||
      row.contains '!' || Source.Rows.Schema.starts left || Source.RowHead.startsWord left "end" || Source.RowHead.anyWord (Source.RowHead.bare left) ["method","extern","asm"]) then
    collect false (fun name => Identifier.valid name true) body (FragmentLocals.logicalRows body)
  else #[]

end WorkerSites
end Vive.Surface.Frame
