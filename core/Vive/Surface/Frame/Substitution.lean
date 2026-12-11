-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Origins
import Vive.Surface.Lexer.ASCII

namespace Vive.Surface.Frame

/-- A symbolic row cell may supply a bare member. Forwarded places
    start with their root, which can be a private fragment name. -/
def memberSpelling (value : String) :=
  Lexer.letter (Lexer.byteAt value 0) || privateName value || value == "*"

def memberBinding? (env : Substitution.Bindings) (key : String) :=
  env[key]?.filter memberSpelling

namespace Substitution

/-- The raw source scanner sees the two characters of a range or
    code qualifier separately. Only a single dot or a colon pair
    selects a member. -/
inductive Qualifier where
  | bare | dot | colon | code
  deriving BEq

def Qualifier.after (q : Qualifier) (c : Char) : Qualifier :=
  if c == '.' then if q == .dot then .bare else .dot
  else if c == ':' then if q == .colon then .code else .colon
  else if c.isWhitespace then q else .bare

/-- A single colon marks a name. A code qualifier or initializer
    marker belongs to the surrounding expression. -/
def labelAt (s : String) (i : String.Pos) : Bool :=
  if _h : i.byteIdx < s.utf8ByteSize then
    let c := s.get i
    if c == ':' then
      let next := s.get (s.next i)
      !(next == ':') && !(next == '=')
    else if c.isWhitespace then labelAt s (s.next i)
    else false
  else false
termination_by s.utf8ByteSize-i.byteIdx
decreasing_by exact Nat.sub_lt_sub_left _h (s.lt_next i)

@[inline] def Qualifier.binding? (q : Qualifier) (env : Bindings) (name : String) (label : Unit → Bool) :=
  env[name]?.filter fun v => memberSpelling v || !(q == .dot || q == .code || label ())

/-- A discarded column still occupies its position in the selected row. -/
def columns (names values : Array String) : List (String × String) :=
  (names.toList.zip values.toList).filter (·.1 != "_")

def environment (names values : Array String) : Bindings :=
  Std.HashMap.ofList (columns names values)

/-- A braced-only parameter has a separate key. Unbraced parameters
    continue to allow interpolation. -/
def interpolation (env : Bindings) (name : String) : Option String :=
  env["{" ++ name ++ "}"]? <|> env[name]?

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
    a binding. Comments, quoted bytes and backtick strings are copied. -/
def step (s : String) (env : Bindings) (i : String.Pos) (q : Qualifier) : Step :=
  let c := s.get i
  let j := s.next i
  if c == '#' || (c == '/' && s.get j == '/') then {stop := s.endPos}
  else if c == '"' || c == '`' then {stop := quotedEnd s c j}
  else if c.isAlpha || c == '_' then
    let stop := nameEnd s j
    let name := s.extract i stop
    ⟨stop, (q.binding? env name (fun _ => labelAt s stop)).map (fun v => (name.length,v))⟩
  else if c == '{' then
    let stop := nameEnd s j
    let name := s.extract j stop
    if s.get stop == '}' then
      match interpolation env name with
      | some v => ⟨s.next stop, some (name.length+2,v)⟩
      | none => {stop}
    else {stop}
  else {stop := j}

private theorem forward (s : String) (env : Bindings) (i : String.Pos) (q : Qualifier)
    (h : i.byteIdx < s.utf8ByteSize) : i.byteIdx < (step s env i q).stop.byteIdx := by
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
    let part := step s env i q
    let next := q.after (s.get i)
    match part.value? with
    | none => scan s env first part.stop row next
    | some (count,value) =>
      let copy := {row with text := row.text ++ s.extract first i}
      scan s env part.stop part.stop (copy.replace count value) next
  else {row with text := row.text ++ s.extract first s.endPos}
termination_by s.utf8ByteSize - i.byteIdx
decreasing_by all_goals exact Nat.sub_lt_sub_left _h (forward s env i q _h)

def text (row : String) (env : Bindings) := (scan row env 0 0 ⟨"",{number := 0}⟩).text

def instantiate (origin : RowOrigin) (authored : String) (indent : Nat)
    (env : Bindings) (indentation := "") : ExpandedRow :=
  let source := authored.drop indent
  let row := (ExpandedRow.mk "" origin).replace (authored.length - source.length) indentation
  if source.trimLeft.startsWith "|" then {row with text := row.text ++ source}
  else scan source env 0 0 row

end Substitution
end Vive.Surface.Frame
