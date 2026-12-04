-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Template

/-! Delimit whitespace-separated operands of a logical call before
    expanding static rows. Selectors, windows and generic arguments
    stay attached to the authored operand at their original sites. -/
namespace Vive.Surface.Frame.Logical
namespace Calls

/-- Skip the longest accepted run before the exclusive limit. -/
@[specialize] def through (limit : Nat) (take : Nat → Bool) (i : Nat) : Nat :=
  if i < limit && take i then through limit take (i+1) else i
termination_by limit-i
decreasing_by simp_all; omega

theorem forward (limit : Nat) (take : Nat → Bool) (i : Nat) : i ≤ through limit take i := by
  rw [through]
  split
  · exact Nat.le_trans (Nat.le_succ i) (forward limit take (i+1))
  · exact Nat.le_refl _
termination_by limit-i
decreasing_by simp_all; omega

@[inline] def loopHead (head : Token) (next : Option Token) :=
  head.text == "static" && next.any (·.text == "for")

@[inline] def literalSource (marker source : Option Token) :=
  marker.any (·.text == "in") && source.any (·.text == "[")

def afterBinder (rest : List Token) :=
  let tail := rest.drop 2
  if rest[1]?.any (fun (t : Token) => t.text == "(") then
    (tail.dropWhile (·.text != ")")).drop 1
  else tail

/-- The declaration source follows a scalar binder or the closing tuple
    delimiter. Only a bracketed source can continue over physical rows. -/
def literalHeader (head : Token) (rest : List Token) :=
  loopHead head rest[0]? &&
    let tail := afterBinder rest
    literalSource tail[0]? tail[1]?

def afterBinderAt (ts : Array Token) (i : Nat) :=
  if ts[i+2]?.any (fun (t : Token) => t.text == "(") then
    through ts.size (fun j => ts[j]!.text != ")") (i+3) + 1
  else i+3

def literal (ts : Array Token) (i : Nat) :=
  loopHead ts[i]! ts[i+1]? &&
    let j := afterBinderAt ts i
    literalSource ts[j]? ts[j+1]?

def beforeClose (ts : Array Token) (i : Nat) := ts[i]!.text != "]"
def sameLine (ts : Array Token) (i j : Nat) := ts[j]!.line == ts[i]!.line

def reserved := ["let","if","else","while","for","with","guard","on","return","fail",
  "goto","static","expand","read","write","drop","clear","match","case","retry","repeat","until",
  "break","continue","yield","unpack!","split","parallel"]

/-- The callee follows any explicit invocation policy. -/
def callee (ts : Array Token) (start limit : Nat) :=
  let name := ts[start]!.text
  if name == "permit" && ts[start+1]!.text == "[" then
    let i := through limit (beforeClose ts) start + 1
    if i < limit && ts[i]!.text == "invoke" then i+1 else i
  else if name == "invoke" || name == "isolated" then start+1 else start

def adjacent (ts : Array Token) (i : Nat) :=
  ts[i]!.column == ts[i-1]!.column + ts[i-1]!.text.length

def selector (ts : Array Token) (i : Nat) := adjacent ts i && ts[i]!.text != "("
/-- Braces belonging to an adjacent name interpolation travel with
    the operand until row substitution joins their spelling. -/
def attached (ts : Array Token) (i : Nat) :=
  adjacent ts i && match ts[i]!.text with
    | "{" => Template.hole ts i
    | "}" => i ≥ 2 && Template.hole ts (i-2)
    | text => !["?","->",";"].contains text

def symbol (ts : Array Token) (i : Nat) := Identifier.valid ts[i]!.text || Template.hole ts i

def atom (ts : Array Token) (i : Nat) :=
  let word := ts[i]!.text
  symbol ts i || word.front.isDigit || word == ".." || word.startsWith "\""

def suffix (word : String) := ["?","else","->","either","or"].contains word

def first? (ts : Array Token) (start limit : Nat) : Option Nat := do
  let head := callee ts start limit
  guard (head < limit && symbol ts head)
  guard (head != start || !reserved.contains ts[start]!.text)
  let i := through limit (selector ts) (head+1)
  guard (i < limit)
  let word := ts[i]!.text
  guard (!suffix word && !["in","then"].contains word)
  return i

/-- Collect maximal attached tokens starting at each argument head.
    The first unconsumed token, if present, starts the continuation. -/
def arguments (ts : Array Token) (limit i : Nat) (out : Array Token) : Option (Nat × Array Token) :=
  if i < limit then
    let head := ts[i]!
    if suffix head.text then some (i,out)
    else if atom ts i then
      let j := through limit (attached ts) (i+1)
      let out := if out.isEmpty then out else out.push (head.toSite.token ",")
      arguments ts limit j (out ++ ts.extract i j)
    else none
  else some (i,out)
termination_by limit-i
decreasing_by have := forward limit (attached ts) (i+1); omega

structure Insert where
  first : Nat
  stop : Nat
  args : Array Token

def inspect (ts : Array Token) (i limit : Nat) : Option Insert := do
  let first ← first? ts i limit
  let (stop,args) ← arguments ts limit first #[]
  return ⟨first,stop,args⟩

def Insert.write (ins : Insert) (ts : Array Token) (copied : Nat) (out : Array Token) :=
  let out := out ++ ts.extract copied ins.first
  let out := out.push (ts[ins.first]!.toSite.token "(") ++ ins.args
  out.push (ts[ins.stop-1]!.toSite.token ")")

/-- The delimiter inserted by `write` occupies the site of the first
    operand. Only written parentheses can introduce a receiver call. -/
def writtenArguments (opening next : Token) :=
  opening.text == "(" && (opening.line != next.line || opening.column != next.column)

/-- Copy unchanged intervals only when an insertion is needed. -/
def walk (ts : Array Token) (i copied : Nat) (out : Array Token) : Array Token :=
  if i+1 < ts.size then
    if literal ts i then
      let j := through (ts.size-1) (beforeClose ts) i
      walk ts (j+1) copied out
    else
      let j := through (ts.size-1) (sameLine ts i) (i+1)
      match inspect ts i j with
      | none => walk ts j copied out
      | some ins => walk ts j ins.stop (ins.write ts copied out)
  else if copied == 0 then ts else out ++ ts.extract copied ts.size
termination_by ts.size-i
decreasing_by
  · have := forward (ts.size-1) (beforeClose ts) i; omega
  all_goals have := forward (ts.size-1) (sameLine ts i) (i+1); omega

end Calls

/-- Normalize statement operands before the ordinary call binder
    interprets modes, fresh results and the failure continuation. -/
def placeCalls (tokens : Array Token) := Calls.walk tokens 0 0 #[]

end Vive.Surface.Frame.Logical
