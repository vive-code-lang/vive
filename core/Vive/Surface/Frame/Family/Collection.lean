-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Arithmetic
import Vive.Surface.Frame.Family.Named
import Vive.Analysis.ResultOrder

/-! Discover the named templates available throughout a file and
    through its direct imports. A definition retains its source
    body and the arithmetic mode in effect at its header. -/
namespace Vive.Surface.Frame
/-- A named selection ends with `in` and an identifier. A literal table ends in
    a closing bracket or opens a multiline list. Ignore trailing trivia. -/
def StaticBlock.byName (line : String) : Bool :=
  match lexFrame "" line 1 with
  | .ok ts => ts[ts.size-3]?.any (·.text == "in") && ts[ts.size-2]?.any (Identifier.valid ·.text)
  | .error _ => false

namespace Collection
open scoped Vive.Analysis.ResultOrder

structure State where
  pos : Nat := 0
  arithmetic : Source.ArithmeticMode := .checked
  families : DeclarationFamilies := {}

def misplaced (line : String) :=
  ["import","family","fragment","instantiate"].any (FamilyDirective.starts line.toSubstring) ||
    FamilyDirective.assembly line.toSubstring

def misplacedAt? (body : FamilyBody) (j := 0) (codes := false) : Option Nat :=
  if h : j < body.rows.size then
    let row := body.rows[j].drop body.indent
    if misplaced row || (!codes && Source.fileGroupDirective row.toSubstring) then some j
    else misplacedAt? body (j+1) (Source.codeRegion codes row.toSubstring)
  else none
termination_by body.rows.size - j

def bodyMarker (line : String) : Bool :=
  if let some tail := line.toSubstring.trimLeft.dropPrefix? "..body".toSubstring then
    !FamilyBody.content tail.toString
  else false

def validate (path : String) (body : FamilyBody) : Except String Unit := do
  if let some j := misplacedAt? body then
    failAt path (Site.atPosition (body.first+j+1) 1) "S_SYNTAX" "unexpected module directive in a template"

def publish (path : String) (lines : Array String) (statements : Bool) (s : State) : Except String State := do
  let first := s.pos+1
  let asm := FamilyDirective.assembly lines[s.pos]!.toSubstring
  let defn := DeclarationFamily.definition statements
  let (n,args,locals) ← DeclarationFamily.readLine (if asm then expect "asm" *> defn else defn) path lines[s.pos]! first
  if s.families.contains n.text then failAt path n.toSite "S_SYNTAX" s!"duplicate family '{n.text}'"
  let body ← FamilyBody.read path lines first
  validate path body
  if statements && (body.rows.filter bodyMarker).size > 1 then
    failAt path n.toSite "S_SYNTAX" "a fragment can contain only one ..body"
  let family := ⟨args,body.rows,path,first+1,body.indent,statements,s.arithmetic,body.literal,locals,asm⟩
  return {s with pos := body.stop, families := s.families.insert n.text family}

def visit (path : String) (lines : Array String) (hidden : Std.HashSet Nat) (s : State) : Except String State := do
  if hidden.contains (s.pos+1) then return {s with pos:=s.pos+1}
  let row := lines[s.pos]!.toSubstring
  -- Named selections restore the incoming mode and require only their
  -- emitted prefix, which is available in the declaration pass.
  if FamilyDirective.selection row && !StaticBlock.byName lines[s.pos]! then
    let block ← StaticBlock.read path lines s.pos
    return {s with pos := block.body.stop, arithmetic := block.arithmetic?.getD s.arithmetic}
  if FamilyDirective.defines row then
    publish path lines (FamilyDirective.statement row) s
  else return {s with pos := s.pos+1, arithmetic := (arithmeticMode? row).getD s.arithmetic}

def run (path : String) (lines : Array String) (hidden : Std.HashSet Nat) (s : State := {}) :
    Except String DeclarationFamilies := do
  if s.pos < lines.size then run path lines hidden (← visit path lines hidden s) else return s.families
partial_fixpoint

/-- Local definitions shadow the importing environment. -/
def scope (path : String) (lines : Array String) (hidden : Std.HashSet Nat) (imports : DeclarationFamilies) :
    Except String DeclarationFamilies := do
  if lines.any (fun line => FamilyDirective.defines line.toSubstring) then
    return imports.union (← run path lines hidden)
  else return imports

end Collection

/-- A declaration family contributes code only when instantiated in a module.
    Its parameters occupy complete symbols or explicit name interpolations. -/
def declarationFamilies (path source : String) : Except String DeclarationFamilies :=
  let (lines,hidden) := Source.Comments.templateRows source
  Collection.run path lines hidden

end Vive.Surface.Frame
