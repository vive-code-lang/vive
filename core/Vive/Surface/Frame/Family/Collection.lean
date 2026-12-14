-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Arithmetic
import Vive.Surface.Frame.Family.Named
import Vive.Surface.Frame.Logical.Traversal
import Vive.Surface.Frame.LocalSyntax
import Vive.Analysis.ResultOrder

/-! Discover the named templates available throughout a file and
    through its direct imports. A definition retains its source
    body and the lexical settings in effect at its header. -/
namespace Vive.Surface.Frame
/-- Named selectors and computed ranges consult the declarations at
    their use site. Literal tables may span several unindented rows. -/
def StaticBlock.needsScope (line : String) : Bool :=
  match lex "" line 1 with
  | .ok ts =>
    (ts.findIdx? (·.text == "in")).any fun i =>
      ts[i+1]?.any (Family.namedSource ·.text) || Family.Range.computed ts (i+1)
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

private def letGroup : Parse (List String) := do
  let (first,rest) ← localNames Surface.take
  discard localAnnotation
  return (first :: rest).map Token.text

private def placeGroup : Parse (List String) := do
  let b ← Logical.placeBinding valueExpression
  return match b.names with
    | .alias name => [name.text]
    | .fields names _ => names.map Prod.fst
    | .remaining _ => []

private def bindingNames (group : Parse (List String)) (c : Cursor) : Array String := Id.run do
  if c.tokens[c.pos]?.any (·.text == "..") then return #[]
  let parser := Family.series group (Surface.accept ",")
  let .ok (groups,_) := Pass.finish parser c | return #[]
  return groups.flatMap List.toArray

/-- Parentheses keep an initializer open across physical rows. -/
def logicalRows (body : Array String) : Array (Array Token) := Id.run do
  let mut rows := #[]
  let mut pending := #[]
  let mut depth := 0
  for i in [:body.size] do
    let .ok tokens := lex "" body[i]! (i+1) | continue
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
private def bindingHeads (tokens : Array Token) : Array String := Id.run do
  let ts := rowTemplate tokens
  -- A literal prefix belongs to the fragment. A leading hole has no
  -- literal name and can still stand for a type or a supplied role.
  let ts := if ts.size == tokens.size then ts else ts.map fun t =>
    if !t.text.contains '{' then t else
      let root := t.text.takeWhile (· != '{')
      {t with text := if root.isEmpty then "_" else root}
  let start := Logical.Calls.inlineStart ts 0 (ts.size-1)
  let word := fun i => (ts[i]?.map Token.text).getD ""
  let head := word start
  let second := word (start+1)
  let c : Cursor := { path := "", tokens := ts, pos := start+1 }
  if second == ":=" || (second == ":" &&
      (word (start+2) == "<eof>" || (Logical.typedInitializer? ts start).isSome)) then
    return #[head]
  if head == "for" then
    return ((Pass.finish traversal c).toOption.map Prod.fst).getD #[]
  if head == "static" then
    if FamilyDirective.operation ts start == "let" then
      return #[second]
    if second == "bytes" then
      return #[word (if word (start+3) == "as" then start+4 else start+2)]
    if Logical.Calls.loopHead ts[start]! ts[start+1]? then
      let .ok (b,_) := Pass.finish (Family.binders true <* Surface.expect "in") { c with pos := start+2 } | return #[]
      return b.names
    return #[]
  if head == "using" then
    let pos := Logical.Layout.Line.usingName ts start
    return if ["=",":=",":"].contains (word (pos+1)) then #[word pos] else #[]
  if (Logical.viewInitializer? ts start).isSome then return #[second]
  if head == "place" then return bindingNames placeGroup c
  if head == "let" then return bindingNames letGroup c
  if head == "edit" then
    let some arrow := ts.findIdx? (·.text == "->") | return #[]
    return bindingNames letGroup {c with pos := arrow+1}
  if Logical.Calls.reserved.contains head then return #[]
  let stop := Logical.Calls.through ts.size (fun i =>
    Identifier.valid (word i) || (word i).front == '`' || word i == ",") start
  unless word stop == ":=" || (Logical.typedInitializer? ts (stop-1)).isSome do return #[]
  return (ts.extract start stop).map Token.text

/-- Syntax binds the written spelling. A declaration using the other
    spelling stays private. Runtime places use their common key. -/
def declared (params : Array TemplateFormal) (locals : Array String) : Std.HashMap String Bool :=
  Std.HashMap.ofList (params.toList.map (fun p => (p.key,!p.input.captured)) ++
    locals.toList.map fun key => (Family.unbraced key,false))

def targets (names : Std.HashMap String Bool) (tokens : Array Token) : Array String :=
  (bindingHeads tokens).map fun key =>
    let name := Source.memberName key
    if key.front == '`' && (tokens[0]?.any (·.text == "static") || names.contains key || names.getD name false) then key
    else DeclarationFamily.placeKey name

def privateKey (key : String) :=
  Identifier.valid (Source.memberName key) true

def infer (reserved : Std.HashMap String Bool) : List String → List String
  | [] => []
  | k::ks =>
    if privateKey k && k != "_" && !reserved.contains k then
      k :: infer (reserved.insert k false) ks
    else infer reserved ks

/-- A nested call or array can contain a selection arrow. Only
    a leading arm arrow can replace the worker's indented body. -/
private def nestedWorker (ts next : Array Token) : Bool := Id.run do
  if next[0]!.column ≤ ts[0]!.column then return false
  let mut depth := 0
  for t in next do
    match t.text with
    | "(" | "[" => depth := depth+1
    | ")" | "]" => depth := depth-1
    | "=>" | ":=" => if depth == 0 then return t.text == ":="
    | _ => pure ()
  return true

/-- A cleanup initializer with no written result can also be a
    constructor. Let its supplied keyword decide. -/
private def workerKeyword? (ts : Array Token) (head : Nat) : Option String :=
  if ts[0]!.text != "using" || ts[head]!.text == "fn" then none else
    let result := Logical.Layout.Line.firstIndex? ts (fun i t =>
      t.text == "=>" || t.text == "->" || t.text == ":" && ts[i-1]!.text == ")") (head+1)
    if result.isSome then none else some ts[head]!.text

private def workerHead? (keys : Array String) (ts : Array Token) (next : Option (Array Token)) :
    Option (Nat × List String × List Nat) := do
  let op ← ts.findIdx? (·.text == ":=")
  let head := op + if ts[op+1]?.any (·.text == "move") then 2 else 1
  guard (ts[head]?.any fun t => placeWord t.text || t.text.contains '{')
  let (names,types) ← Logical.workerHeader? ts head (next.any (nestedWorker ts))
  return (head,(names.map (Source.memberName ∘ Token.text)).filter keys.contains,types)

private def workerSites (keys : Array String) (body : Array String)
    (rows : Array (Array Token)) : Array (List (Nat × Option String)) := Id.run do
  if keys.isEmpty then return #[]
  let mut sites := #[]
  let mut stack : List (Nat × Option String × List String) := []
  let rows := rows.filter (·.size > 1)
  for j in [:rows.size] do
    let row := rows[j]!
    let first := row[0]!
    stack := stack.dropWhile (·.1 >= first.column)
    if stack.isEmpty && !row.any (·.text == ":=") then continue
    let ts := rowTemplate row
    let worker := workerHead? keys ts rows[j+1]?
    if stack.isEmpty && !worker.any (fun (_,roles,_) => !roles.isEmpty) then continue
    for i in [:ts.size] do
      if let some (head,roles,types) := worker then
        if i == head+1 && !roles.isEmpty then stack := (first.column,workerKeyword? ts head,roles) :: stack
        if types.contains i then continue
      let t := ts[i]!
      let name := Source.memberName t.text
      for (_,head,roles) in stack do
        if roles.contains name then
          let remaining := (body[t.line-1]!.toSubstring.drop (t.column-1)).bsize
          while sites.size < t.line do sites := sites.push []
          sites := sites.modify (t.line-1) fun xs => (remaining,head) :: xs
  return sites

/-- A formal can supply a name to the caller. Other literal
    roots of declarations in a statement fragment belong to this invocation. -/
def resolve (runtime : Bool) (params : Array TemplateFormal) (rows : Array String)
    (written : Option (Array String)) : FragmentLocals :=
  let keys := written.getD #[]
  if !runtime then {keys} else
    let reserved := declared params keys
    let lines := logicalRows rows
    let keys := keys ++ (infer reserved (lines.flatMap (targets reserved)).toList).toArray
    let roles := (params.map fun f => Family.roleKey f.key) ++
      keys.filterMap (fun key => if key.front == '`' then some (Family.roleKey key) else none)
    {keys, workers := workerSites roles rows lines}

end FragmentLocals

namespace Collection
open scoped Vive.Analysis.ResultOrder

structure State where
  pos : Nat := 0
  arithmetic : Source.ArithmeticMode := .checked
  families : DeclarationFamilies := {}
  roles : RoleDirectives := #[]

def State.record (s : State) (text : String) :=
  if Source.Bodies.isPlaceDeclaration text.toSubstring ||
      Source.Bodies.isSignatureDeclaration text.toSubstring && (lex "" text (s.pos+1)).toOption.any Logical.isDefaults then
    s.roles.push (s.pos+1,text)
  else s.roles

def misplaced (line : String) :=
  let row := line.toSubstring
  (FamilyDirective.starts row "import" || FamilyDirective.defines row || FamilyDirective.applies row || Source.fileGroupDirective row) &&
    !(FamilyDirective.nextWord line line.utf8ByteSize 0 1).toOption.join.any Logical.Layout.Line.destination

def misplacedAt? (body : FamilyBody) (asm := false) : Option Nat :=
  FamilyBody.firstStart? body.rows (fun line => misplaced (line.drop body.indent)) asm

def bodyMarker (line : String) : Bool :=
  if let some tail := Source.RowHead.dropPrefix? line.toSubstring.trimLeft "..body" then
    !FamilyBody.content tail.toString
  else false

def validate (path : String) (body : FamilyBody) (asm := false) : Except String Unit := do
  if let some j := misplacedAt? body asm then
    failAt path (Site.atPosition (body.first+j+1) 1) "S_SYNTAX" "unexpected module directive in a template"

def publish (path : String) (lines : Array String) (statements : Bool) (s : State) : Except String State := do
  let first := s.pos+1
  let row := lines[s.pos]!
  let asm := FamilyDirective.assembly row.toSubstring
  let exported := FamilyDirective.starts row.toSubstring "pub"
  let head := FamilyBody.group lines s.pos
  let (n,args,locals) ← DeclarationFamily.readLine (DeclarationFamily.reader statements asm exported) path head.2 first
  if s.families.contains n.text then failAt path n.toSite "S_SYNTAX" s!"duplicate family '{n.text}'"
  let body ← FamilyBody.read path lines head.1 asm
  validate path body asm
  if statements && (body.rows.filter bodyMarker).size > 1 then
    failAt path n.toSite "S_SYNTAX" "a fragment can contain only one ..body"
  let locals := FragmentLocals.resolve (statements && !asm) args body.rows locals
  let family : DeclarationFamily :=
    { parameters := args, body := body.rows, file := path, firstLine := body.first+1,
      sourceSite? := if body.first == first then none else some (path,first,1),
      indent := body.indent, statements, arithmetic := s.arithmetic, literal := body.literal.forMode asm,
      locals, assembly := asm, exported, roles := if statements then #[] else s.roles }
  return {s with pos := body.stop, families := s.families.insert n.text family}

def visit (path : String) (lines : Array String) (hidden : Std.HashSet Nat) (s : State) : Except String State := do
  if hidden.contains (s.pos+1) then return {s with pos:=s.pos+1}
  let row := lines[s.pos]!.toSubstring
  -- Skip explicit tables, which can span several unindented header rows.
  if FamilyDirective.selection row && !StaticBlock.needsScope (FamilyBody.group lines s.pos).2 then
    let block ← StaticBlock.read path lines s.pos
    return {s with pos := block.body.stop}
  if FamilyDirective.defines row then
    publish path lines (FamilyDirective.statement row) s
  else
    let mode := arithmeticMode? row
    return {s with pos := s.pos+1, arithmetic := mode.getD s.arithmetic, roles := s.record lines[s.pos]!}

def run (path : String) (lines : Array String) (hidden : Std.HashSet Nat) (s : State := {}) :
    Except String DeclarationFamilies := do
  if s.pos < lines.size then run path lines hidden (← visit path lines hidden s) else return s.families
partial_fixpoint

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
  Collection.run path input (Source.Comments.templateMask input)

end Vive.Surface.Frame
