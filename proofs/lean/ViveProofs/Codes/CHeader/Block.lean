-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.CHeader.Arguments
import Vive.Identifier

namespace ViveProofs.Codes.CHeader

open Text.Fields (strip strip_iff)

structure Row where
  name : String
  tag : Nat
  attrs : List Argument
  deriving Repr

def Row.arguments (r : Row) := Argument.name r.name :: .number r.tag :: r.attrs

def intro (param : String) := ("  " ++ param ++ "(").toList

def trailer (rows : List Row) := if rows.isEmpty then [] else [' ','\\']

/-- The callback takes a member name, its numeric value, and then the
    attributes in schema order. Its closing parenthesis ends the row. -/
def Invocation (param : String) (r : Row) (line : String) (following : List Row) :=
  ∃ body, line.toList = intro param ++ body ∧ Arguments r.arguments body (trailer following)

private def invokes (param : String) (r : Row) (line : String) (following : List Row) :=
  (strip (intro param) line.toList).bind (arguments? r.arguments) == some (trailer following)

private theorem invokes_iff : invokes p r line more ↔ Invocation p r line more := by
  simp [invokes,Invocation,Option.bind_eq_some,strip_iff,arguments_iff]

inductive Block (param : String) : List Row → List String → Prop
  | done : Block param [] source
  | more (inv : Invocation param r line rs) (tail : Block param rs lines) : Block param (r::rs) (line::lines)

private def block (p : String) : List Row → List String → Bool
  | [],_ => true
  | r::rs,line::lines => invokes p r line rs && block p rs lines
  | _,_ => false

private theorem block_iff : block p rows lines ↔ Block p rows lines := by
  induction rows generalizing lines with
  | nil => exact ⟨fun _ => .done, fun _ => rfl⟩
  | cons r rs ih =>
    cases lines with
    | nil => exact ⟨by intro h; contradiction, fun h => by cases h⟩
    | cons line lines =>
      simp only [block,Bool.and_eq_true,invokes_iff,ih]
      exact ⟨fun ⟨a,b⟩ => .more a b, fun h => by cases h; constructor <;> assumption⟩

theorem Block.get {i : Nat} (h : Block p rows lines) (entry : rows[i]? = some r) :
    ∃ line, lines[i]? = some line ∧ Invocation p r line (rows.drop (i+1)) := by
  induction h generalizing i with
  | done => contradiction
  | more inv tail ih =>
    cases i with
    | zero => cases Option.some.inj entry; exact ⟨_,rfl,inv⟩
    | succ _ => exact ih entry

def Fresh (param : String) (rows : List Row) :=
  Vive.Identifier.valid param ∧ param ≠ "HUGE_VAL" ∧ param ≠ "HUGE_VALF" ∧ ∀ r ∈ rows, param ≠ r.name

instance (s : String) (rs : List Row) : Decidable (Fresh s rs) := by unfold Fresh; infer_instance

def directive (symbol param : String) := "#define " ++ symbol ++ "(" ++ param ++ ") \\"

/-- One complete function-like macro at a known physical header line.
    Its parameter is distinct from every identifier in the arguments. -/
structure Written (header symbol : String) (rows : List Row) where
  index : Nat
  param : String
  fresh : Fresh param rows
  start : (header.splitOn "\n")[index]? = some (directive symbol param)
  body : Block param rows ((header.splitOn "\n").drop (index+1))

theorem Written.atRow (w : Written header symbol rows) {i : Nat} (entry : rows[i]? = some r) :
    ∃ line, (header.splitOn "\n")[w.index+1+i]? = some line ∧ Invocation w.param r line (rows.drop (i+1)) := by
  obtain ⟨line,source,inv⟩ := w.body.get entry
  exact ⟨line,by simpa using source,inv⟩

def written? (header symbol : String) (rows : List Row) : Option (Written header symbol rows) := do
  let lines := header.splitOn "\n"
  let marker := "#define " ++ symbol ++ "("
  let i ← lines.findIdx? (·.startsWith marker)
  let param := (lines[i]!.drop marker.length).takeWhile (· != ')')
  if h : Fresh param rows ∧ lines[i]? = some (directive symbol param) ∧ block param rows (lines.drop (i+1)) then
    return ⟨i,param,h.1,h.2.1,block_iff.mp h.2.2⟩
  none


end ViveProofs.Codes.CHeader
