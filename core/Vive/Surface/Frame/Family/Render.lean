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
  unless Identifier.valid v || v.front.isDigit do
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

/-- Literal lines do not substitute bare register, opcode or operand names.
    A fragment call inside an instruction block receives the enclosing
    bindings, as does the declaration margin or a bound `instructions`. -/
def bindings (raw : Source.AssemblyText.Literals rows asm) (indent i : Nat) (env : Bindings) : Bindings :=
  if raw.val.contains i &&
      (let line := rows[i]!
       line.toSubstring.trimLeft.front == '|' ||
         !env.contains "instructions" && !FamilyDirective.invokes line.toSubstring &&
         ((line.drop indent).front.isWhitespace ||
          (line.drop indent).toList.takeWhile (fun c => c.isAlphanum || c == '_') == "instructions".toList))
  then {} else env

def expandLiteral (file : String) (origin : RowOrigin) (row : String) (indent : Nat)
    (bindings : Bindings) (pad : String) : Except String ExpandedRow :=
  let source := row.drop indent
  let count := row.length - source.length
  scan file source origin.number bindings 0 0 (count+1) ((ExpandedRow.mk "" origin).replace count pad) true

end Assembly

def expandLine (file : String) (origin : RowOrigin) (row : String) (indent : Nat)
    (bindings : Bindings) (pad := "") : Except String ExpandedRow := do
  let body := row.toSubstring.trimLeft
  let some asm := body.dropPrefix? "|>".toSubstring
    | return Substitution.instantiate origin row (min indent body.startPos.byteIdx) bindings pad
  let spaces := row.extract 0 body.startPos
  let start := (ExpandedRow.mk "" origin).replace (min indent spaces.length) pad
  let out := ({start with text := start.text ++ spaces.drop indent} : ExpandedRow).replace 2 "|"
  Assembly.scan file row origin.number bindings asm.startPos asm.startPos (spaces.length+3) out

def ExpandedRow.annotate (out : ExpandedRow) (notes : Option LocalKeys) :=
  notes.elim out fun keys => {out with origin := {out.origin with joins? := some keys}}

/-- Check joined inputs in the emitted row. A body can still discard a
    statement, so keep its issue at the exact occurrence until then. -/
def issueNames (delayed : Unit → Bool) (file source : String) (raw : ExpandedRow) :
    Except Nat (Option LocalKeys) := do
  let issues := Substitution.nameIssues source raw
  if issues.isEmpty || (source.toSubstring.trimLeft.dropPrefix? "|>".toSubstring).isSome then return none
  let mut notes := none
  for bad in issues do
    let defer := bad.hyphen || raw.origin.statement?.isSome || delayed ()
    let issued? := if defer then bad.marked? file (raw.annotate notes) else none
    if let some issued := issued? then notes := some issued
    else if !bad.hyphen then throw bad.column
  return notes

def expandIn (delayed : Unit → Bool) (file : String) (origin : RowOrigin) (row : String) (indent : Nat)
    (bindings : Bindings) (pad := "") : Except String ExpandedRow := do
  let raw ← expandLine file origin row indent bindings pad
  match issueNames delayed file row raw with
  | .ok notes => return raw.annotate notes
  | .error column => failAt file (Site.atPosition origin.number column) "S_SYNTAX" "joined inputs must form one name"

/-- Only a worker body will still prune statement arms. A declaration
    header and its record or table rows must be read now. -/
def workerBody (rows : Array String) (j : Nat) (bindings : Bindings) : Bool := Id.run do
  let mut column := FamilyBody.padding rows[j]!
  for offset in [:j] do
    let row := AssemblyHead.read rows[j-offset-1]!
    if row.text.isEmpty || row.padding ≥ column then continue
    let head := Substitution.text row.text.toString bindings
    if Source.Bodies.logicalHead head.toSubstring then return true
    column := row.padding
  return false

def templateRole (rows : Source.AssemblyText.Literals lines asm) (j : Nat) : RowRole :=
  let label? := rows.val.labels[j]?
  match rows.val.operands[j]? with
  | none => .head label?
  | some q => .operand q label?

def WorkerSite.pending (site : WorkerSite) (env : Bindings) :=
  site.inherited?.any fun key => env.contains key || key.front == '`' && env.contains (Identifier.inside key)

def WorkerSites.inputs (sites : WorkerSites) (j : Nat) (env : Bindings) (pending := false) :=
  let active (cs : List WorkerCondition) :=
    cs.all (fun c => (bindName env c.key == c.token) == c.present)
  (sites[j]?.getD []).filterMap fun site =>
    let relevant := if pending then site.pending env else site.inherited?.isNone
    if relevant && active site.conditions && !site.annotations.any active then some site.distance else none

/-- Even a worker with no private inputs can forward an authored hole. -/
@[inline] def LocalRow.authored? (source : String) (keys : LocalKeys) (workerInputs pending : List Nat := []) : Option LocalRow :=
  if keys.isEmpty && workerInputs.isEmpty && pending.isEmpty && !source.contains '{' then none else some {source,keys,workerInputs,pending}

def FamilyBody.slot (body : FamilyBody) (j : Nat) (env : Bindings) : RowOrigin :=
  let workerInputs := body.workers.get.inputs j env
  let pending := body.workers.get.inputs j env true
  {number := body.first+j+1, caller := env, role := templateRole body.literal j,
   fragment := LocalRow.authored? body.rows[j]! {} workerInputs pending}

def FamilyBody.expandRow (body : FamilyBody) (file : String) (j : Nat) (env : Bindings) :=
  expandIn (fun _ => workerBody body.rows j env) file (body.slot j env)
    body.rows[j]! body.indent (Assembly.bindings body.literal body.indent j env)

def DeclarationFamily.row (family : DeclarationFamily) (j : Nat)
    (bindings : Bindings) (indentation := "") : ExpandedRow :=
  Substitution.instantiate {number := family.firstLine+j, file := some family.file, role := templateRole family.literal j}
    family.body[j]! (min family.indent (FamilyBody.padding family.body[j]!)) bindings indentation

private def DeclarationFamily.origin (family : DeclarationFamily) (j : Nat) (keys : LocalKeys)
    (workerInputs pending : List Nat := []) : RowOrigin :=
  {number := family.firstLine+j, file := some family.file, statement? := family.statement?, role := templateRole family.literal j,
   fragment := LocalRow.authored? family.body[j]! keys workerInputs pending}

def DeclarationFamily.expandRow (family : DeclarationFamily) (j : Nat)
    (bindings : Bindings) (indentation := "") (keys : LocalKeys := {}) (privateRoots : PrivateRoots := .pure {})
    (instance? : Option FamilyInstance := none) (indent := family.indent) :=
  let workers := family.locals.workers
  let origin := family.origin j keys (workers.inputs j bindings) (workers.inputs j bindings true)
  expandIn (fun _ => workerBody family.body j bindings) family.file {origin with caller := bindings,privateRoots,instance?} family.body[j]! indent
    (Assembly.bindings family.literal indent j bindings) indentation

def DeclarationFamily.expandLiteral (family : DeclarationFamily) (j : Nat)
    (bindings : Bindings) (indentation := "") (keys : LocalKeys := {}) (indent := family.indent) :=
  Assembly.expandLiteral family.file (family.origin j keys) family.body[j]! indent bindings indentation

end Vive.Surface.Frame
