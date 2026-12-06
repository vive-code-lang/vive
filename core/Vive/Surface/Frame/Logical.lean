-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Header
import Vive.Surface.Frame.Logical.Calls
import Vive.Surface.Frame.Logical.Static
import Vive.Surface.Frame.Logical.Layout.Line
import Vive.Surface.Frame.Family
import Vive.Surface.Frame.Codes

namespace Vive.Surface.Frame.Logical

namespace Layout

/-- Close deeper blocks at the first token of the next line. The
    current column and its parents form a nonempty indentation stack. -/
def align (path : String) (first : Token) (level : Nat) (parents : List Nat) (out : Array Token) :
    Except String (Array Token × List Nat) :=
  if level == first.column then .ok (out,parents)
  else match parents with
    | above :: rest =>
      if first.column < level then align path first above rest (out.push (first.toSite.token "}"))
      else mismatch
    | [] => mismatch
where
  mismatch := failAt path first.toSite "S_SYNTAX" s!"inconsistent indentation, align this statement at column {level}"

/-- Find the next physical line, stopping before the final marker.
    The flag records a possible qualified code name in this line. -/
def scan (tokens : Array Token) (row : Nat) (codes : Bool) (pos : Nat) (qualified : Bool) : Nat × Bool :=
  if h : pos+1 < tokens.size then
    let tok := tokens[pos]
    if tok.line == row then
      let found := if codes && !qualified then
        if tok.text == ":" then tokens[pos+1].text == ":" else tok.text.contains ':'
      else qualified
      scan tokens row codes (pos+1) found
    else (pos,qualified)
  else (pos,qualified)
termination_by tokens.size-pos

theorem scan_forward (tokens row codes pos qualified) : pos ≤ (scan tokens row codes pos qualified).1 := by
  rw [scan]
  split
  · dsimp only
    split
    · exact Nat.le_trans (Nat.le_succ _) (scan_forward _ _ _ _ _)
    · exact Nat.le_refl _
  · exact Nat.le_refl _
termination_by tokens.size-pos

theorem scan_progress (active : pos+1 < tokens.size) :
    pos < (scan tokens tokens[pos].line codes pos false).1 := by
  rw [scan,dif_pos active]
  simp only [beq_self_eq_true,↓reduceIte]
  exact scan_forward _ _ _ _ _

def finish (eof : Token) (parents : List Nat) (out : Array Token) :=
  let close := eof.toSite.token "}"
  let out := parents.foldl (fun xs _ => xs.push close) out
  (out.push close).push eof

def Ending.opens : Ending → Bool
  | .block _ | .binding _ => true
  | _ => false

/-- Resolve any family labels, and require a deeper child for a block
    header. The pending delimiter still carries the header's location. -/
def render (path : String) (tokens : Array Token) (codes : Codes) (start stop : Nat)
    (qualified : Bool) : Except String Emission := do
  let line := tokens.extract start stop
  let input := if qualified then codes.resolve path line else .ok line
  let line ← input
  let indented := stop+1 < tokens.size && tokens[stop]!.column > line[0]!.column
  let emission ← emit path line indented
  if emission.ending.opens && !indented then
    let first := line[0]!
    return ← failAt path first.toSite "S_SYNTAX"
      s!"expected an indented block after '{first.text}', start its body beyond column {first.column}"
  return emission

def Emission.write (e : Emission) (out : Array Token) :=
  match e.ending with
  | .complete => out ++ e.tokens
  | .semi site => (out ++ e.tokens).push (site.token ";")
  | .block first => (out ++ e.tokens).push (first.toSite.token "{")
  | .binding first => ((out.push (first.toSite.token "{")) ++ e.tokens).push (first.toSite.token ";")

def boundary (head : Token) (out : Array Token) :=
  if head.text == "\n" then out else out.push head

/-- Assemble braced syntax from consecutive lines. A generated line
    break closes nested indentation without introducing a scope. -/
def walk (path : String) (tokens : Array Token) (codes : Codes) (hasCodes : Bool)
    (pos level : Nat) (parents : List Nat) (out : Array Token) : Except String (Array Token) := do
  if active : pos+1 < tokens.size then
    let head := tokens[pos]
    let (out,parents) ← align path head level parents out
    if head.text == "{" || head.text == "}" || head.text == "\n" then
      walk path tokens codes hasCodes (pos+1) head.column parents (boundary head out)
    else
      have progress : pos < (scan tokens tokens[pos].line hasCodes pos false).1 := scan_progress active
      let row := scan tokens head.line hasCodes pos false
      let stop := row.1
      let emission ← render path tokens codes pos stop row.2
      let level := if emission.ending.opens then tokens[stop]!.column else head.column
      let parents := if emission.ending.opens then head.column :: parents else parents
      walk path tokens codes hasCodes stop level parents (emission.write out)
  else return finish tokens.back! parents out
termination_by tokens.size-pos
decreasing_by all_goals omega

def read (path : String) (tokens : Array Token) (codes : Codes) : Except String (Array Token) :=
  let first := tokens[0]!
  walk path tokens codes (!codes.direct.isEmpty || codes.indirect.isSome) 0 first.column [] #[first.toSite.token "{"]

end Layout

def Header.exits (h : Header) (arithmetic : WordArithmetic := .checked)
    (qualifier := "") : Except String LogicalExits := do
  let procedure := h.declaration.procedure.get!
  let claimed := h.inputs.filter (·.mode == "take")
  let cleanup := fun (fields : List String) =>
    claimed.filter (fun p => !fields.contains p.name) |>.map (·.name)
  let floatParam ← if procedure.name.contains ':' then do
    let d ← Core.declaredProc procedure.name
    pure (if d.floatFamily then d.params.head? else none)
    else pure none
  return {
    floatParam, qualifier
    arithmetic := h.declaration.wordArithmetic.getD arithmetic
    success := h.outputs.map (·.name), failure := h.failure
    clearSuccess := cleanup (h.outputs.map (·.name)), clearFailure := cleanup h.failure
    declaration := h.declaration.header
    readOnly := (h.inputs.filter fun p => p.mode.isEmpty).map (·.name)
  }

namespace CodeScope

/-- Anchor the implicit family at the first colon. Keep explicit
    families, including interpolated names, in their original scope. -/
def relative (ts : Array Token) (i : Nat) : Bool :=
  ts[i]!.text == ":" && ts[i+1]!.text == ":" && Template.adjacent ts i &&
    !(Template.adjacent ts (i-1) &&
      (Identifier.valid ts[i-1]!.text || ts[i-1]!.text == "}"))

def qualify (family : String) (ts : Array Token) (i : Nat) (out : Array Token) : Array Token :=
  if h : i+1 < ts.size then
    let t := ts[i]
    let out := if relative ts i then out.push (t.toSite.token family) else out
    qualify family ts (i+1) (out.push t)
  else out.push ts.back!
termination_by ts.size-i

/-- A leading default applies to just this procedure. Ordinary bodies
    bypass qualification. Only the normal code resolver reads member values. -/
def read (path : String) (ts : Array Token) (codes : Codes) : Except String (Array Token) :=
  if h : 3 < ts.size then
    if ts[0].text == "codes" && ts[1].text == ":" && ts[2].line == ts[0].line &&
        Identifier.valid ts[2].text && ts[3].line != ts[2].line then
      if (codes.group? ts[2].text).isNone then
        failAt path ts[2].toSite "S_SYNTAX" s!"unknown code family '{ts[2].text}'"
      else if ts[3].text != "<eof>" && ts[3].column != ts[0].column then
        failAt path ts[3].toSite "S_SYNTAX" "align the procedure body with its code family"
      else .ok (qualify ts[2].text ts 3 #[])
    else .ok ts
  else .ok ts

end CodeScope

def prepareBody (path : String) (tokens : Array Token) (tables : Family.Scope) := do
  let scopedBody ← CodeScope.read path tokens tables.codes
  let expanded ← expandStatic tables path (placeCalls scopedBody)
  Layout.read path (markedInputs expanded) tables.codes

def Header.expressionBody (h : Header) (path : String) (tables : Family.Scope := {}) : Except String (Array Token) := do
  let s := h.expression[0]!.toSite
  let body := if h.expression[0]!.text == "if" || h.outputs.isEmpty then h.expression
    else #[s.token "return"] ++ h.expression
  prepareBody path (body.push (s.token "<eof>")) tables

def Header.body (h : Header) (path source : String) (firstLine : Nat) (tables : Family.Scope := {}) : Except String (Array Token) := do
  let tokens ← lexFrame path source firstLine
  if h.expression.isEmpty then prepareBody path tokens tables
  else if _extra : tokens.size > 1 then
    failAt path tokens[0].toSite "S_SYNTAX" "unexpected indented text after an inline body"
  else h.expressionBody path tables

end Vive.Surface.Frame.Logical
