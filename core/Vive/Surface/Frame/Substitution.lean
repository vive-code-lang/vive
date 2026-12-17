-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Analysis.Zipped
import Vive.Surface.Frame.Family.Directive
import Vive.Surface.Frame.Family.Integer
import Vive.Surface.Frame.Origins
import Vive.Surface.Frame.LocalSyntax

namespace Vive.Surface.Frame

namespace Substitution

/-- Resolve a statement word, including adjacent literal and bound pieces. -/
def keyword (env : Bindings) (locals : Option LocalRow) (ts : Array Token) (i : Nat) :=
  let resolve := fun k =>
    let value := env[k]? <|> if k.front == '{' then Family.explicit? env (Family.unbraced k) else none
    match value with
    | none => k
    | some v =>
      match (locals.bind (·.keys.find? k)).map (·.marks) with
      | some [(0,m)] => (m.word? v).getD v
      | _ => v
  if Template.starts ts i then Template.gather ts i "" resolve
  else (i+1,resolve ts[i]!.text)

private def localAt (env : Bindings) (locals : Option LocalRow) (source : String) (remaining : Nat) : Bool := Id.run do
  let pos := ⟨source.utf8ByteSize - remaining⟩
  if source.get (source.prev pos) == '(' then return false
  let .ok ts := lex "" source 1 | return false
  let column := (source.extract 0 pos).length + 1
  let some i := ts.findIdx? (·.column == column) | return false
  return localLabel ts i (keyword env locals ts)

/-- Bare members and call labels are literal. A colon can also introduce the type
    of a private local. Preserve its identity and let the operand reader
    recover its authored spelling when the colon names an argument. -/
@[inline] def Qualifier.binding? (q : Qualifier) (env : Bindings) (name : String) (label : Unit → Bool)
    (locals : Option LocalRow) (remaining : Nat) (source : String) :=
  env[name]?.filter fun _ =>
    if locals.any (·.workerInputs.contains remaining) then false else
    -- A literal suffix after a hole cannot acquire a private local's identity.
    if q.embedded && source.get (source.prev ⟨source.utf8ByteSize - remaining⟩) == '}' &&
        (locals.bind (·.keys[name]?)).any (fun k => !k.marks.isEmpty) then false else
    -- Fragment calls expand before the statement reader sees a token.
    let invocation := name == "expand" && (q matches .bare) && (locals.bind (·.keys[name]?)).any (·.declared) &&
      let start := source.toSubstring.trimLeft
      start.bsize == remaining && FamilyDirective.starts start name
    (!invocation && !(q matches .dot | .code) && (q.headerName || !label () ||
      (locals.bind (·.keys[name]?)).any (·.declared) || localAt env locals source remaining)) ||
      locals.any (·.supplied remaining)

/-- A discarded column still occupies its position in the selected row. -/
def columns (names values : Array String) : List (String × String) :=
  (names.toList.zip values.toList).filter (·.1 != "_")

/-- Add the named cells of one ordered row. -/
abbrev addColumns (env : Bindings) (names values : Array String) :=
  env.insertMany (columns names values)

/-- Bind selected values and lexical roles in the same order. -/
@[inline] def foldColumns (names values : Array String) (init : α) (step : α → String → String → α) :=
  Analysis.Zipped.foldlArray names values init fun acc key value =>
    if key != "_" then step acc key value else acc

theorem foldColumns_eq (names values : Array String) (init : α) (step : α → String → String → α) :
    foldColumns names values init step = (columns names values).foldl (fun acc (k,v) => step acc k v) init := by
  rw [columns,List.foldl_filter,foldColumns,Analysis.Zipped.foldlArray,←Array.foldl_toList,Array.toList_zip]

private def fill (env : Bindings) (names values : Array String) :=
  foldColumns names values env (·.insert · ·)

@[csimp] private theorem addColumns_eq : addColumns = fill := by
  funext env names values
  rw [addColumns,Analysis.insertMany_foldl,fill,foldColumns_eq]

def environment (names values : Array String) : Bindings :=
  addColumns {} names values

/-- A name fragment uses the digits of a constant. An expression
    retains the integer conversion in the original cell. -/
def spelling (embedded : Bool) (v : String) :=
  if embedded then (integerCell? v).elim v (toString ∘ Prod.snd) else v

def interpolation (env : Bindings) (name : String) (embedded := true) : Option String :=
  (env["{" ++ name ++ "}"]? <|> Family.explicit? env name).map (spelling embedded)

/-- Scan the identifier tail after a name character, digit or opening brace. -/
@[inline] def nameAfter (s : String) (i : String.Pos) : String.Pos :=
  ⟨(Lexer.nameEnd s ⟨(s.next i).byteIdx,s.lt_next i⟩).val⟩

/-- Start at the opening quote. An unterminated token has no more bindings. -/
def quotedEnd (s : String) (q : Char) (i : String.Pos) : String.Pos :=
  match Lexer.quoteEnd s (Lexer.ascii q) (Lexer.Offset.first i.byteIdx) 0 false with
  | some (stop,_) => ⟨stop.val⟩
  | none => s.endPos

theorem nameAfter_forward (s : String) (i : String.Pos) : i.byteIdx < (nameAfter s i).byteIdx :=
  (Lexer.nameEnd s ⟨(s.next i).byteIdx,s.lt_next i⟩).property

def holeEnd (s : String) (i : String.Pos) :=
  let j := s.next i
  if s.get j == '`' then quotedEnd s '`' j else nameAfter s i

structure Step where
  stop : String.Pos
  /-- A matched binding, with the width of its original token in characters. -/
  value? : Option (Nat × String) := none

/-- Scan one token. A symbol or explicit {name} interpolation can name
    a binding. Copy numerals, comments and quoted bytes. -/
@[inline] def step (s : String) (env : Bindings) (i : String.Pos) (q : Qualifier) (locals : Option LocalRow := none)
    (label? : Option Nat := none) : Step :=
  let c := s.get i
  let j := s.next i
  if c == '#' || (c == '/' && s.get j == '/') then {stop := s.endPos}
  else if c == '"' then {stop := quotedEnd s c i}
  else if c == '`' || c.isAlpha || c == '_' then
    let quoted := c == '`'
    let stop := if quoted then quotedEnd s c i else nameAfter s i
    if Lexer.bytePrefix s i.byteIdx (Lexer.ascii c) != 0 then {stop}
    else
      let key := s.extract i stop
      let name := if quoted && (locals.bind (·.keys.find? key)).any (·.declared) && !env.contains key then Identifier.inside key else key
      let remaining := s.utf8ByteSize-i.byteIdx
      let label := fun _ => label?.any (· == remaining) || labelAt s stop
      ⟨stop, (q.binding? env name label locals remaining s).map (fun v => (key.length,v))⟩
  else if c.isDigit then {stop := nameAfter s i}
  else if c == '{' then
    let stop := holeEnd s i
    let name := s.extract j stop
    if s.get stop == '}' then
      match interpolation env name q.embedded with
      | some v => ⟨s.next stop, some (name.length+2,v)⟩
      | none => {stop}
    else {stop}
  else {stop := j}

private theorem forward (s : String) (env : Bindings) (i : String.Pos) (q : Qualifier)
    (h : i.byteIdx < s.utf8ByteSize) : i.byteIdx < (step s env i q locals label?).stop.byteIdx := by
  have one := s.lt_next i
  have word := nameAfter_forward s i
  have bound (mark : Char) (j : String.Pos) (le : i.byteIdx ≤ j.byteIdx) :
      i.byteIdx < (quotedEnd s mark j).byteIdx := by
    unfold quotedEnd
    split
    · next stop _ _ => exact Nat.lt_of_le_of_lt le stop.property
    · exact h
  have hole : i.byteIdx < (holeEnd s i).byteIdx := by
    simp only [holeEnd]
    split
    · exact bound _ _ (Nat.le_of_lt one)
    · exact word
  have bracket := s.lt_next (holeEnd s i)
  have quote := bound (s.get i) i (Nat.le_refl _)
  simp only [step]
  repeat' first | split | exact h | (dsimp only; omega)

/-- Buffer a literal span until a binding is found. This keeps copying
    and recording its replacement together at the actual byte boundary. -/
def scan (s : String) (env : Bindings) (first i : String.Pos) (row : ExpandedRow)
    (q : Qualifier := .bare) : ExpandedRow :=
  if _h : i.byteIdx < s.utf8ByteSize then
    let part := step s env i q row.origin.fragment row.origin.role.label?
    let next := q.after (s.get i) fun _ => s.extract i part.stop
    match part.value? with
    | none => scan s env first part.stop row next
    | some (count,value) =>
      let copy := {row with text := row.text ++ s.extract first i}
      scan s env part.stop part.stop (copy.replace count value) (next.replaced value)
  else {row with text := row.text ++ s.extract first s.endPos}
termination_by s.utf8ByteSize - i.byteIdx
decreasing_by all_goals exact Nat.sub_lt_sub_left _h (forward s env i q _h)

def text (row : String) (env : Bindings) := (scan row env 0 0 ⟨"",{number := 0}⟩).text

def instantiate (origin : RowOrigin) (authored : String) (indent : Nat)
    (env : Bindings) (indentation := "") : ExpandedRow :=
  let source := authored.drop indent
  let row := (ExpandedRow.mk "" origin).replace (authored.length - source.length) indentation
  if env.isEmpty then {row with text := row.text ++ source}
  else scan source env 0 0 row origin.role.qualifier

structure NameIssue where
  column : Nat
  first : Nat
  stop : Nat
  hyphen : Bool

def NameIssue.includes (bad : NameIssue) (t : Token) :=
  bad.first < t.column && t.column ≤ bad.stop

def NameIssue.note (bad : NameIssue) (site : String × Nat) (key : LocalKey) (i : Nat) : LocalKey :=
  let prior := (key.parameters.lookup i).getD []
  {key with parameters := (i,(site,.malformed bad.column) :: prior) :: key.parameters}

/-- A later evaluation can fill a placeholder. It cannot remove
    a separator already emitted outside it. -/
def nameSpelling (value : String) : Bool := Id.run do
  let text := (value.replace Identifier.privatePrefix "_").replace "`" ""
  if !text.contains '{' then
    if Identifier.valid text true then return true
    -- A value or length can be a complete numerical literal.
    let magnitude := if value.front == '-' then value.drop 1 else value
    unless magnitude.front.isDigit do return false
    let .ok #[t,_] := lex "" magnitude 1 | return false
    return t.text == magnitude
  let mut depth := 0
  for c in text.toList do
    if c == '{' then depth := depth+1
    else if c == '}' then depth := depth-1
    else if depth == 0 && !(Template.nameChar c || c == '-') then return false
  return true

/-- Edits in source order still have their recorded offsets in the
    emitted ASCII row. Plain identifier characters cannot insert syntax. -/
private def plainEdits (authored : String) (row : ExpandedRow) : Bool := Id.run do
  let s := row.text
  if s.length != s.utf8ByteSize then return false
  let mut last := s.length
  for e in row.origin.changes do
    let stop := e.start+e.inserted
    if stop > last then return false
    last := e.start
    let v : Substring := ⟨s,⟨e.start⟩,⟨stop⟩⟩
    if e.start == 0 && (e.removed == 0 || authored.front.isWhitespace) && v.all Char.isWhitespace then continue
    if v.isEmpty || !v.all Template.nameChar then return false
    if v.front.isDigit && (e.start == 0 || !Template.nameChar (s.get ⟨e.start-1⟩)) then return false
  return true

/-- A numeral followed by a hole can complete a longer literal. -/
def joinedStart (ts : Array Token) (i : Nat) :=
  Template.starts ts i || ts[i]!.text.front.isDigit && Template.follows ts (i+1)

/-- Identify the manufactured part of one name, using the same adjacent
    pieces as the statement binder and the actual edits to this row. -/
def nameIssues (authored : String) (row : ExpandedRow) : Array NameIssue := Id.run do
  if row.origin.changes.isEmpty || !(authored.contains '{' || authored.contains '`') then return #[]
  if plainEdits authored row then return #[]
  let .ok tokens := lex "" authored 1 | return #[]
  let mut issues := #[]
  let ts := tokens.map fun t =>
    if t.text.front == '`' then {t with role := .composed []} else t
  let edits := row.origin.changes.reverse
  let emitted := fun (col : Nat) => edits.foldl (init := col) fun pos e =>
    if pos < e.start+e.removed then pos else pos-e.removed+e.inserted
  let mut stop := 0
  for i in [:ts.size] do
    if i < stop || !joinedStart ts i then continue
    let first := (Template.piece ts i "" id).1
    let (last,_) := Template.gather ts i ""
    stop := last
    let computed := Template.adjacent ts (last-1) && ts[last]!.text == "{" &&
      Template.adjacent ts last && ts[last+1]!.text == "("
    let after := i ≥ 2 && ts[i-2]!.text == ")" && ts[i-1]!.text == "}" && Template.adjacent ts (i-1)
    if first == last && !computed && !after then continue
    let from_ := ts[i]!.column-1
    let to_ := ts[last-1]!.endColumn-1
    let raw := (authored.drop from_).take (to_-from_)
    let left := emitted from_
    let value := (row.text.drop left).take (emitted to_ - left)
    if value == raw then continue
    if !nameSpelling (if after then "_" ++ value else value) then
      issues := issues.push ⟨ts[i]!.column,left,emitted to_,false⟩
    else if value.contains '-' then
      -- An unquoted hyphen can be part of a nominal type. Only the
      -- expression reader knows if this punctuation became subtraction.
      let mut depth := 0
      for t in (lex "" value 1).toOption.getD #[] do
        if t.text == "{" then depth := depth+1
        else if t.text == "}" then depth := depth-1
        else if depth == 0 && t.text == "-" then
          if (i > 0 && ts[i-1]!.text == "::") ||
              (i ≥ 3 && ts[i-1]!.text == "." && ts[i-3]!.text == "::") then
            issues := issues.push ⟨ts[i]!.column,left,emitted to_,false⟩
            break
          issues := issues.push ⟨ts[i]!.column,left+t.column-1,left+t.column,true⟩
  return issues

def NameIssue.marked? (bad : NameIssue) (file : String) (row : ExpandedRow) : Option LocalKeys := do
  let file := (row.origin.statement?.map Prod.fst).getD file
  guard row.origin.fragment.isSome
  let ts ← (lex "" row.text 1).toOption
  let mut keys := row.origin.joins?.getD {}
  let mut changed := false
  for t in ts do
    unless bad.includes t do continue
    let .bound name _ offset := row.origin.token t.column | continue
    let key := (keys.find? name).getD {}
    keys := keys.insert name (bad.note (file,row.origin.number) key offset)
    changed := true
  guard changed
  return keys

end Substitution

def bindName (bindings : Std.HashMap String String) (name : String) : String :=
  if !name.contains '{' then bindings.getD name name
  else if privateName name then
    -- Keep the private prefix out of the source scanner, which reads backticks as quotes.
    let base := name.takeWhile (· != '{')
    base ++ Substitution.text (name.drop base.length) bindings
  else Substitution.text name bindings

end Vive.Surface.Frame
