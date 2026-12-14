-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Directive
import Vive.Surface.Frame.Family.Integer
import Vive.Surface.Frame.Origins
import Vive.Surface.Frame.LocalSyntax

namespace Vive.Surface.Frame

namespace Substitution

/-- The raw source scanner sees the two characters of a range or
    code qualifier separately. Only a single dot or a colon pair
    selects a member. -/
inductive Qualifier where
  | bare | dot | colon | code | attached | procedure | declaration | name | gap | selector
  deriving BEq

@[inline] def procedureHead (s : String) := s == "fn" || s == "proc" || s == "signature"

def Qualifier.embedded (q : Qualifier) := q == .attached || q == .procedure || q == .name

@[inline] def Qualifier.headerName (q : Qualifier) := q == .declaration || q == .selector

/-- Before the inputs, a colon can follow the name, a generic parameter
    or a signature selector. Whitespace can separate any of those terms.
    Specialize on the word reader to avoid duplicating the scanner's
    continuation at every qualifier branch. -/
@[specialize] def Qualifier.after (q : Qualifier) (c : Char) (word : Unit → String) : Qualifier :=
  let head := q == .name || q == .gap
  if c == '.' then if q == .dot then .bare else .dot
  else if c == ':' then
    if q == .colon || q == .selector then .code
    else if head || q == .procedure || q == .declaration then .selector else .colon
  else if head && (c == '<' || c == ',') then .declaration
  else if head && (c == '>' || c.isWhitespace) then .gap
  else if c.isWhitespace then if q == .procedure then .declaration else if q == .attached then .bare else q
  else if (q.headerName || q == .name) && (c.isAlphanum || c == '_' || c == '{' || c == '`') then .name
  else if q == .gap && c == 'c' && word () == "cold" then .name
  else if (c == 'f' || c == 'p' || c == 's') && procedureHead (word ()) then .procedure
  else if c.isAlpha || c == '_' || c == '{' then .attached else .bare

/-- A family can supply the declaration keyword itself. -/
@[inline] def Qualifier.replaced (q : Qualifier) (value : String) :=
  if q == .attached && procedureHead value then .procedure else q

/-- Resolve a statement word, including adjacent literal and bound pieces. -/
def keyword (env : Bindings) (locals : Option LocalRow) (ts : Array Token) (i : Nat) :=
  let resolve := fun k =>
    let value := env[k]? <|> if k.front == '{' then env[Family.unbraced k]? else none
    match value with
    | none => k
    | some v =>
      match (locals.bind (·.keys.find? k)).map (·.marks) with
      | some [(0,m)] => (m.word? v).getD v
      | _ => v
  if Template.starts ts i then Template.gather ts i "" resolve
  else (i+1,resolve ts[i]!.text)

/-- A legal header can start with a composed word even inside an
    initializer. Replay the header context across complete words. -/
private def headerAt (ts : Array Token) (i : Nat) (pick : Nat → Nat × String) : Bool := Id.run do
  -- Opening the inputs ends any preceding header.
  let marker := ts[:i].findRev? (fun t => t.text matches "(" | "{")
  unless marker.any (·.text == "{") do return false
  let mut first := 0
  let mut q := Qualifier.bare
  for j in [:i] do
    if j < first then continue
    let (next,word) := pick j
    first := next
    q := q.after word.front fun _ => word
    if !Template.adjacent ts (next-1) then q := q.after ' ' fun _ => ""
  return q.headerName

private def localAt (env : Bindings) (locals : Option LocalRow) (source : String) (remaining : Nat) : Bool := Id.run do
  let pos := ⟨source.utf8ByteSize - remaining⟩
  if source.get (source.prev pos) == '(' then return false
  let .ok ts := lex "" source 1 | return false
  let column := (source.extract 0 pos).length + 1
  let some i := ts.findIdx? (·.column == column) | return false
  let pick := keyword env locals ts
  return localLabel ts i pick || headerAt ts i pick

/-- Bare members and call labels are literal. A colon can also introduce the type
    of a private local. Preserve its identity and let the operand reader
    recover its authored spelling when the colon names an argument. -/
@[inline] def Qualifier.binding? (q : Qualifier) (env : Bindings) (name : String) (label : Unit → Bool)
    (locals : Option LocalRow) (remaining : Nat) (source : String) :=
  env[name]?.filter fun _ =>
    -- Fragment calls expand before the statement reader sees a token.
    let invocation := name == "expand" && q == .bare && (locals.bind (·.keys[name]?)).any (·.declared) &&
      let start := source.toSubstring.trimLeft
      start.bsize == remaining && FamilyDirective.starts start name
    (!invocation && q != .dot && q != .code && (q.headerName || !label () ||
      (locals.bind (·.keys[name]?)).any (·.declared) || localAt env locals source remaining)) ||
      locals.any (·.supplied remaining)

/-- A quoted place can name a private declaration. Quoted selectors
    and syntax inputs keep their literal names. -/
def Qualifier.quoted? (q : Qualifier) (env : Bindings) (key : String) (locals : Option LocalRow) : Option String :=
  if q != .dot && q != .code && (locals.bind (·.keys.find? key)).any (·.declared) then
    env[key]? <|> env[(key.drop 1).dropRight 1]?
  else none

/-- A discarded column still occupies its position in the selected row. -/
def columns (names values : Array String) : List (String × String) :=
  (names.toList.zip values.toList).filter (·.1 != "_")

def environment (names values : Array String) : Bindings :=
  Std.HashMap.ofList (columns names values)

/-- A name fragment uses the digits of a constant. An expression
    retains the integer conversion in the original cell. -/
def spelling (embedded : Bool) (v : String) :=
  if embedded then (integerCell? v).elim v (toString ∘ Prod.snd) else v

def interpolation (env : Bindings) (name : String) (embedded := true) : Option String :=
  (env["{" ++ name ++ "}"]? <|> env[name]?).map (spelling embedded)

def nameEnd (s : String) (i : String.Pos) : String.Pos :=
  if _h : i.byteIdx < s.utf8ByteSize then
    let c := s.get i
    if c.isAlphanum || c == '_' then nameEnd s (s.next i) else i
  else i
termination_by s.utf8ByteSize - i.byteIdx
decreasing_by exact Nat.sub_lt_sub_left _h (s.lt_next i)

def quotedEnd (s : String) (q : Char) (i : String.Pos) : String.Pos :=
  if _h : i.byteIdx < s.utf8ByteSize then
    let c := s.get i
    let j := s.next i
    if c == q then j
    else if c == '\\' && !s.atEnd j then quotedEnd s q (s.next j)
    else quotedEnd s q j
  else i
termination_by s.utf8ByteSize - i.byteIdx
decreasing_by
  · exact Nat.sub_lt_sub_left _h (Nat.lt_trans (s.lt_next i) (s.lt_next _))
  · exact Nat.sub_lt_sub_left _h (s.lt_next i)

theorem nameEnd_forward (s : String) (i : String.Pos) : i.byteIdx ≤ (nameEnd s i).byteIdx := by
  fun_induction nameEnd <;> rw [nameEnd.eq_1] <;> simp_all +zetaDelta only [ite_false,ite_true,dite_false,dite_true,Bool.false_eq_true,Nat.le_refl]
  exact Nat.le_trans (Nat.le_of_lt (s.lt_next _)) (by assumption)

private theorem quotedEnd_forward (s : String) (q : Char) (i : String.Pos) :
    i.byteIdx ≤ (quotedEnd s q i).byteIdx := by
  fun_induction quotedEnd <;> rw [quotedEnd.eq_1] <;> simp_all +zetaDelta only [ite_false,ite_true,dite_false,dite_true,Bool.false_eq_true,Nat.le_refl]
  · exact Nat.le_of_lt (s.lt_next _)
  · exact Nat.le_trans (Nat.le_of_lt (Nat.lt_trans (s.lt_next _) (s.lt_next _))) (by assumption)
  · exact Nat.le_trans (Nat.le_of_lt (s.lt_next _)) (by assumption)

structure Step where
  stop : String.Pos
  /-- A matched binding, with the width of its original token in characters. -/
  value? : Option (Nat × String) := none

/-- Scan one token. A symbol or explicit {name} interpolation can name
    a binding. Copy numerals, comments and quoted bytes. -/
def step (s : String) (env : Bindings) (i : String.Pos) (q : Qualifier) (locals : Option LocalRow := none) : Step :=
  let c := s.get i
  let j := s.next i
  if c == '#' || (c == '/' && s.get j == '/') then {stop := s.endPos}
  else if c == '"' then {stop := quotedEnd s c j}
  else if c == '`' then
    let stop := quotedEnd s c j
    let key := s.extract i stop
    ⟨stop,(q.quoted? env key locals).map fun v => (key.length,v)⟩
  else if c.isAlpha || c == '_' then
    let stop := nameEnd s j
    let name := s.extract i stop
    if (name == "b" || name == "be") && s.get stop == '"' then {stop}
    else ⟨stop, (q.binding? env name (fun _ => labelAt s stop) locals (s.utf8ByteSize-i.byteIdx) s).map (fun v => (name.length,v))⟩
  else if c.isDigit then {stop := nameEnd s j}
  else if c == '{' then
    let stop := nameEnd s j
    let name := s.extract j stop
    if s.get stop == '}' then
      match interpolation env name q.embedded with
      | some v => ⟨s.next stop, some (name.length+2,v)⟩
      | none => {stop}
    else {stop}
  else {stop := j}

private theorem forward (s : String) (env : Bindings) (i : String.Pos) (q : Qualifier)
    (h : i.byteIdx < s.utf8ByteSize) : i.byteIdx < (step s env i q locals).stop.byteIdx := by
  have one := s.lt_next i
  have word := nameEnd_forward s (s.next i)
  have bracket := s.lt_next (nameEnd s (s.next i))
  have quote := quotedEnd_forward s (s.get i) (s.next i)
  simp only [step]
  repeat' first | split | exact h | (dsimp only; omega)

/-- Buffer a literal span until a binding is found. This keeps copying
    and recording its replacement together at the actual byte boundary. -/
def scan (s : String) (env : Bindings) (first i : String.Pos) (row : ExpandedRow)
    (q : Qualifier := .bare) : ExpandedRow :=
  if _h : i.byteIdx < s.utf8ByteSize then
    let part := step s env i q row.origin.fragment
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
  else scan source env 0 0 row

end Substitution
end Vive.Surface.Frame
