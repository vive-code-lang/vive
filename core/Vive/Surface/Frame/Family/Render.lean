-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Declarations
import Vive.Surface.Frame.Substitution
import Vive.Surface.Frame.Family.Block
import Vive.Surface.Frame.Family.Directive

/-! Render a template row with its authored column map. Raw assembly
    begins with '|'. The explicit '|>' form substitutes only complete
    braced names, preserving surrounding instructions and registers. -/
namespace Vive.Surface.Frame
open Substitution (Bindings)

namespace Assembly

@[inline] def parameter? (source : String) (pos : String.Pos) : Option (String × String.Pos) :=
  if source.get pos != '{' then none else
    let start := source.next pos
    let stop := Substitution.nameAfter source pos
    if source.get stop == '}' && Lexer.letter (Lexer.byteAt source start.byteIdx) then
      some (source.extract start stop,source.next stop) else none

/-- A staged literal substitutes a whole braced name only if it is bound.
    An explicit GNU template still requires each such name to be bound. -/
@[inline] def reference? (source : String) (pos : String.Pos) (env : Bindings) (literal : Bool) :=
  let bound := (parameter? source pos).map fun (name,stop) => (name,stop,Substitution.interpolation env name)
  bound.filter fun (_,_,v) => !literal || v.isSome

private theorem forward (h : parameter? source pos = some (name,stop)) : pos.byteIdx < stop.byteIdx := by
  have := Substitution.nameAfter_forward source pos
  have := source.lt_next (Substitution.nameAfter source pos)
  unfold parameter? at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h; omega
    · cases h

def value (file : String) (site : Site) (name : String) (binding : Option String) : Except String String := do
  let some v := binding | failAt file site "S_SYNTAX" s!"unknown assembly parameter '{name}'"
  unless v != "" && Text.scan v Template.nameChar == v.utf8ByteSize do
    failAt file site "S_SYNTAX" s!"assembly parameter '{name}' needs an integer or identifier"
  return v

/-- Buffer literal spans between substitutions. The input column counts
    authored scalars independently of the length of each replacement. -/
def scan (file source : String) (line : Nat) (env : Bindings) (first pos : String.Pos)
    (column : Nat) (out : ExpandedRow) (literal := false) : Except String ExpandedRow := do
  if _live : pos.byteIdx < source.utf8ByteSize then
    match h : reference? source pos env literal with
    | some (name,stop,binding) =>
      let v ← value file (.atPosition line column) name binding
      let copy := {out with text := out.text ++ source.extract first pos}
      scan file source line env stop stop (column+name.length+2) (copy.replace (name.length+2) v) literal
    | none => scan file source line env first (source.next pos) (column+1) out literal
  else return {out with text := out.text ++ source.extract first source.endPos}
termination_by source.utf8ByteSize - pos.byteIdx
decreasing_by
  · obtain ⟨⟨_,_⟩,raw,eq⟩ := Option.map_eq_some.mp (Option.filter_eq_some.mp h).1
    cases eq
    exact Nat.sub_lt_sub_left _live (forward raw)
  · exact Nat.sub_lt_sub_left _live (source.lt_next pos)

/-- Only fragment calls read ordinary inputs among literal instructions. -/
def bindings (raw : Source.AssemblyText.Literals rows asm) (i : Nat) (env : Bindings) : Bindings :=
  if raw.val.contains i then {} else env

def expandLiteral (file : String) (origin : RowOrigin) (row : String) (indent : Nat)
    (bindings : Bindings) (pad : String) : Except String ExpandedRow :=
  let source := row.drop indent
  let count := row.length - source.length
  scan file source origin.number bindings 0 0 (count+1) ((ExpandedRow.mk "" origin).replace count pad) true

end Assembly

def expandLine (file : String) (origin : RowOrigin) (row : String) (indent : Nat)
    (bindings : Bindings) (pad := "") (digits := false) : Except String ExpandedRow := do
  let body := row.toSubstring.trimLeft
  let some asm := body.dropPrefix? "|>".toSubstring
    | return Substitution.instantiate origin row (min indent body.startPos.byteIdx) bindings pad digits
  let spaces := row.extract 0 body.startPos
  let start := (ExpandedRow.mk "" origin).replace (min indent spaces.length) pad
  let out := ({start with text := start.text ++ spaces.drop indent} : ExpandedRow).replace 2 "|"
  Assembly.scan file row origin.number bindings asm.startPos asm.startPos (spaces.length+3) out

def ExpandedRow.annotate (out : ExpandedRow) (notes : Option LocalKeys) :=
  notes.elim out fun keys => {out with origin := {out.origin with joins? := some keys}}

inductive RowIssue where
  | joined (column : Nat)
  | keyword (column : Nat) (word : String)

def RowIssue.problem (issue : RowIssue) (file : String) (line : Nat) : Except String ExpandedRow :=
  let target := match issue with
    | .joined col => (col,"joined inputs must form one name")
    | .keyword col word => (col,s!"write '{word}' directly here")
  failAt file (Site.atPosition line target.1) "S_SYNTAX" target.2

/-- Declarations consume their schema now. A worker body can still
    discard a statement, so retain its name issue at the occurrence. -/
def rowIssues (delay : Unit → Bool) (file source : String) (raw : ExpandedRow)
    (schema? : Option Source.Rows.Schema.Shape) : Except RowIssue (Option LocalKeys) := do
  if let some schema := schema? then
    if schema.annotated && Substitution.plainEdits source raw then return none
    (Source.Rows.Schema.check schema raw.origin raw.text).mapError fun (col,w) => .keyword col w
  let issues := Substitution.nameIssues source raw
  if issues.isEmpty || (source.toSubstring.trimLeft.dropPrefix? "|>".toSubstring).isSome then return none
  let mut notes := none
  for bad in issues do
    let defer := bad.hyphen || raw.origin.statement?.isSome || delay ()
    let issued? := if defer then bad.marked? file (raw.annotate notes) else none
    if let some issued := issued? then notes := some issued
    else if !bad.hyphen then throw (.joined bad.column)
  return notes

def expandIn (delayed : Unit → Bool) (file : String) (origin : RowOrigin) (row : String) (indent : Nat)
    (bindings : Bindings) (pad := "") (worker? : Option WorkerRow := none) : Except String ExpandedRow := do
  let schema? := worker?.bind (·.schema?)
  let digits := schema?.isSome || worker?.any (·.instruction)
  let raw ← expandLine file origin row indent bindings pad digits
  match rowIssues delayed file row raw schema? with
  | .ok notes => return raw.annotate notes
  | .error issue => issue.problem file origin.number

/-- Only a worker body will still prune statement arms. A declaration
    header and its record or table rows must be read now. -/
def workerBody (rows : Array String) (j : Nat) : Bool := Id.run do
  let mut column := FamilyBody.padding rows[j]!
  for offset in [:j] do
    let row := AssemblyHead.read rows[j-offset-1]!
    if row.text.isEmpty || row.padding ≥ column then continue
    if Source.Bodies.logicalHead row.text then return true
    column := row.padding
  return false

def templateRole (rows : Source.AssemblyText.Literals lines asm) (j : Nat) (margin? : Option Nat) : RowRole :=
  let label? := rows.val.labels[j]?
  match rows.val.operands[j]? with
  | some q => .operand q label?
  | none =>
    if rows.val.clauses.contains j || margin?.any (fun m => FamilyBody.padding lines[j]! ≤ m) then .declaration label?
    else .head label?

def DeclarationFamily.rowRole (family : DeclarationFamily) (j : Nat) :=
  templateRole family.literal j (if family.statements || family.locals.workers[j]?.any (·.instruction) then none else some family.indent)

def WorkerSites.inputs (sites : WorkerSites) (j : Nat) (env : Bindings) (pending := false) : List Nat :=
  match sites[j]? with
  | none => []
  | some row =>
    if !pending then row.fixed
    else row.inherited.filterMap fun (key,distance) => if env.contains key then some distance else none

/-- A bare slot can carry a grouped value. Keep its authored name and
    source even when the row has no private keys or braced holes. -/
def FamilyBody.slot (body : FamilyBody) (j : Nat) (env : Bindings) : RowOrigin :=
  let destinations := (body.workers.get[j]?.map (·.destinations)).getD []
  let workerInputs := body.workers.get.inputs j env
  let pending := body.workers.get.inputs j env true
  {number := body.first+j+1, caller := env, role := templateRole body.literal j (if body.workers.get[j]?.any (·.instruction) then none else some body.indent),
   fragment := some {source := body.rows[j]!,keys := {},workerInputs,pending,destinations}}

def FamilyBody.expandRow (body : FamilyBody) (file : String) (j : Nat) (env : Bindings) :=
  expandIn (fun _ => workerBody body.rows j) file (body.slot j env)
    body.rows[j]! body.indent (Assembly.bindings body.literal j env) "" body.workers.get[j]?

def DeclarationFamily.row (family : DeclarationFamily) (j : Nat)
    (bindings : Bindings) (indentation := "") : ExpandedRow :=
  Substitution.instantiate {number := family.firstLine+j, file := some family.file, role := family.rowRole j}
    family.body[j]! (min family.indent (FamilyBody.padding family.body[j]!)) bindings indentation

private def DeclarationFamily.origin (family : DeclarationFamily) (j : Nat) (keys : LocalKeys)
    (workerInputs pending : List Nat := []) : RowOrigin :=
  let destinations := (family.locals.workers[j]?.map (·.destinations)).getD []
  {number := family.firstLine+j, file := some family.file, statement? := family.statement?, role := family.rowRole j,
   boundary := if family.statements then .ordinary else .emitted family.definitionId,
   fragment := some {source := family.body[j]!,keys,workerInputs,pending,destinations}}

def DeclarationFamily.expandRow (family : DeclarationFamily) (j : Nat)
    (bindings : Bindings) (indentation := "") (keys : LocalKeys := {}) (privateRoots : PrivateRoots := .pure {})
    (instance? : Option FamilyInstance := none) (indent := family.indent) :=
  let workers := family.locals.workers
  let origin := family.origin j keys (workers.inputs j bindings) (workers.inputs j bindings true)
  expandIn (fun _ => workerBody family.body j) family.file {origin with caller := bindings,privateRoots,instance?} family.body[j]! indent
    (Assembly.bindings family.literal j bindings) indentation workers[j]?

/-- Keep the lexical site of a consumed selector without emitting an instruction. -/
def DeclarationFamily.selectionRow (family : DeclarationFamily) (j : Nat) (keys : LocalKeys) :=
  (ExpandedRow.mk "" (family.origin j keys)).replace family.body[j]!.length ""

def DeclarationFamily.expandLiteral (family : DeclarationFamily) (j : Nat)
    (bindings : Bindings) (indentation := "") (keys : LocalKeys := {}) (indent := family.indent) :=
  Assembly.expandLiteral family.file (family.origin j keys) family.body[j]! indent bindings indentation

end Vive.Surface.Frame
