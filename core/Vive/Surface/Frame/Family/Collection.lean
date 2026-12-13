-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Arithmetic
import Vive.Surface.Frame.Family.Named
import Vive.Surface.Frame.Logical.Traversal
import Vive.Surface.Frame.LocalSyntax
import Vive.Analysis.ResultOrder

/-! Discover the named templates available throughout a file and
    through its direct imports. A definition retains its source
    body and the arithmetic mode in effect at its header. -/
namespace Vive.Surface.Frame
/-- Named selectors and computed ranges consult the declarations at
    their use site. Literal tables may span several unindented rows. -/
def StaticBlock.needsScope (line : String) : Bool :=
  match lexFrame "" line 1 with
  | .ok ts =>
    (ts[ts.size-3]?.any (·.text == "in") && ts[ts.size-2]?.any (Identifier.valid ·.text)) ||
      (ts.findIdx? (·.text == "in")).any (fun i => Family.Range.computed ts (i+1))
  | .error _ => false

namespace FragmentLocals

/-- Only the traversal binders are needed. Its input expressions can
    still refer to template parameters. A set item uses an existing place. -/
def traversal : Parse (Array String) := do
  let ordinal ← Family.index? false true
  let (first,rest) ← Logical.traversalItems
  Surface.expect "in"
  return ordinal.toList.toArray ++ ((#[first] ++ rest).filterMap fun b =>
    if b.mode == .assign then none else some b.item.text)

/-- A fragment has the ordinary lexical groups, but its initializers can
    still contain unsubstituted operators. Skip them as template arguments.
    A local function owns the rest of its signature and result list. -/
private def letGroup : Parse (List String) := do
  let (first,rest) ← localNames Surface.take
  discard localAnnotation
  if ← Surface.accept "=" then
    let c ← get
    unless Logical.Layout.Line.functionBody c.tokens c.pos (bodyFollows := true) do
      DeclarationFamily.valueSpan false
  return (first :: rest).map Token.text

private def letNames (c : Cursor) : Array String := Id.run do
  if c.tokens[c.pos]?.any (·.text == "..") then return #[]
  -- A composed name can stand for a type argument. It cannot name an
  -- inferred local. The discard symbol has both properties.
  let tokens := c.tokens.map fun t =>
    if t.text.contains '{' && t.text.contains '}' then {t with text := "_"} else t
  let parser := Family.series letGroup (Surface.accept ",")
  let .ok (groups,_) := Pass.finish parser {c with tokens} | return #[]
  return groups.flatMap List.toArray

/-- Parentheses keep an initializer open across physical rows. A closing
    row can introduce more groups in the same declaration. -/
def logicalRows (body : Array String) : Array (Array Token) := Id.run do
  let mut rows := #[]
  let mut pending := #[]
  let mut depth := 0
  for i in [:body.size] do
    let .ok tokens := lexFrame "" body[i]! (i+1) | continue
    for t in tokens do depth := Logical.Rows.depthAfter t.text depth
    let row := if pending.isEmpty then tokens else pending ++ tokens
    if depth == 0 then
      rows := rows.push row
      pending := #[]
    else pending := row.pop
  return rows

/-- Inspect the binding heads of a logical row. Calls and projections
    have no implicit declarations here. The ordinary reader checks the
    selected statements after argument substitution. -/
def targets (tokens : Array Token) : Array String := Id.run do
  let ts := rowTemplate tokens
  let start := Logical.Calls.inlineStart ts 0 (ts.size-1)
  let word := fun i => (ts[i]?.map Token.text).getD ""
  let head := word start
  let second := word (start+1)
  let c : Cursor := { path := "", tokens := ts, pos := start+1 }
  if head == "for" then
    return ((Pass.finish traversal c).toOption.map Prod.fst).getD #[]
  if head == "static" then
    if FamilyDirective.operation ts start == "let" then
      return #[word (FamilyDirective.bindingHead ts start).1]
    if Logical.Calls.loopHead ts[start]! ts[start+1]? then
      let .ok (b,_) := Pass.finish (Family.binders true <* Surface.expect "in") { c with pos := start+2 } | return #[]
      return b.names
    return #[]
  if head == "using" then
    let pos := Logical.Layout.Line.usingName ts start
    return if ["=",":=",":"].contains (word (pos+1)) then #[word pos] else #[]
  if (Logical.viewInitializer? ts start).isSome then return #[second]
  if (Logical.typedInitializer? ts start).isSome then return #[head]
  if head == "place" then return if word (start+2) == "=" then #[second] else #[]
  if head == "let" then return letNames c
  if Logical.Calls.reserved.contains head then return #[]
  let stop := Logical.Calls.through ts.size (fun i =>
    Identifier.valid (word i) || Family.joinedName (word i) || word i == ",") start
  unless ["=",":="].contains (word stop) || (Logical.typedInitializer? ts (stop-1)).isSome do return #[]
  let mut names := (ts.extract start stop).map Token.text
  if word stop == "=" then
    for i in [stop+1:ts.size:2] do
      if word (i+1) != "=" then break
      names := names.push (word i)
  return names

def infer (reserved : Std.HashSet String) : List String → List String
  | [] => []
  | k::ks =>
    if Identifier.valid k && k != "_" && !reserved.contains k then
      k :: infer (reserved.insert k) ks
    else infer reserved ks

/-- Expand the marker once, before publishing a template. All inputs
    and explicitly private names take precedence in either spelling. -/
def resolve (params : Array TemplateFormal) (rows : Array String)
    (locals : Option (Array String)) : Option (Array String) := locals.map fun ks =>
  if !ks.contains ".." then ks else
    let keys := ks.filter (· != "..")
    let reserved := Std.HashSet.ofList (((params.map (·.key)) ++ keys).toList.map Family.unbraced)
    keys ++ (infer reserved ((logicalRows rows).flatMap targets).toList).toArray

end FragmentLocals

namespace Collection
open scoped Vive.Analysis.ResultOrder

structure State where
  pos : Nat := 0
  arithmetic : Source.ArithmeticMode := .checked
  families : DeclarationFamilies := {}
  modeUse? : Option (Nat × String) := none

def misplaced (line : String) :=
  let row := line.toSubstring
  FamilyDirective.starts row "import" || FamilyDirective.defines row || FamilyDirective.applies row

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
  let row := lines[s.pos]!
  let asm := FamilyDirective.assembly row.toSubstring
  let exported := FamilyDirective.starts row.toSubstring "pub"
  let (n,args,locals) ← DeclarationFamily.readLine (DeclarationFamily.reader statements asm exported) path row first
  if s.families.contains n.text then failAt path n.toSite "S_SYNTAX" s!"duplicate family '{n.text}'"
  let body ← FamilyBody.read path lines first
  validate path body
  if statements && (body.rows.filter bodyMarker).size > 1 then
    failAt path n.toSite "S_SYNTAX" "a fragment can contain only one ..body"
  let locals := FragmentLocals.resolve args body.rows locals
  let family := ⟨args,body.rows,path,first+1,body.indent,statements,s.arithmetic,body.literal,locals,asm,s.modeUse?,none,none,exported⟩
  return {s with pos := body.stop, families := s.families.insert n.text family}

def visit (path : String) (lines : Array String) (hidden : Std.HashSet Nat) (s : State) : Except String State := do
  if hidden.contains (s.pos+1) then return {s with pos:=s.pos+1}
  let row := lines[s.pos]!.toSubstring
  -- Skip explicit tables, which can span several unindented header rows.
  if FamilyDirective.selection row && !StaticBlock.needsScope lines[s.pos]! then
    let block ← StaticBlock.read path lines s.pos
    return {s with pos := block.body.stop}
  if FamilyDirective.defines row then
    publish path lines (FamilyDirective.statement row) s
  else
    let mode := arithmeticMode? row
    let modeUse? :=
      if FamilyDirective.pair row "defaults" ".." then some (s.pos+1,lines[s.pos]!)
      else if mode.isSome then none else s.modeUse?
    return {s with pos := s.pos+1, arithmetic := mode.getD s.arithmetic, modeUse?}

def run (path : String) (lines : Array String) (hidden : Std.HashSet Nat) (s : State := {}) :
    Except String DeclarationFamilies := do
  if s.pos < lines.size then run path lines hidden (← visit path lines hidden s) else return s.families
partial_fixpoint

/-- Resolve the policy in the defining file before publishing its package-relative name. -/
def captureModes (origin : String) (local_ : DeclarationFamilies) (imports : TemplateScope) : DeclarationFamilies :=
  let known := imports.extend local_
  local_.map fun _ f => {f with file := origin, arithmetic := f.initialMode known, modeUse? := none}

/-- Local definitions shadow the importing environment. -/
def scope (path : String) (lines : Array String) (hidden : Std.HashSet Nat) (imports : TemplateScope) :
    Except String TemplateScope := do
  if lines.any (fun line => FamilyDirective.defines line.toSubstring) then
    return imports.extend (← run path lines hidden)
  else return imports

end Collection

/-- A declaration family contributes code only when instantiated in a module.
    Its parameters occupy complete symbols or explicit name interpolations. -/
def declarationFamilies (path source : String) : Except String DeclarationFamilies :=
  let input := Source.Comments.templateRows source
  Collection.run path input.1 (Source.Comments.templateMask input)

end Vive.Surface.Frame
