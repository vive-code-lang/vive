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
namespace FragmentLocals

/-- Only the traversal binders are needed. Its input expressions can
    still refer to template parameters. A set item uses an existing place. -/
def traversal : Parse (Array String) := do
  let ordinal ← Family.index? false true
  let (first,rest) ← Logical.traversalItems
  Surface.expect "in"
  return ordinal.toList.toArray ++ ((#[first] ++ rest).filterMap fun b =>
    if b.mode == .assign then none else some b.item.text)

/-- A generated declaration keeps the authored name beside its literal root. -/
private def writtenName (t : Token) :=
  if let .spelling original := t.role then original else t.text

private def letGroup : Parse (List String) := do
  let (first,rest) ← localNames Surface.take
  discard localAnnotation
  return (first :: rest).map writtenName

private def placeGroup : Parse (List String) := do
  let b ← Logical.placeBinding valueExpression
  return match b.names with
    | .alias name => [writtenName name]
    | .fields names _ => names.map Prod.fst
    | .remaining _ => []

private def bindingNames (group : Parse (List String)) (c : Cursor) : Array String := Id.run do
  if c.tokens[c.pos]?.any (·.text == "..") then return #[]
  let parser := Family.series group (Surface.accept ",")
  let .ok (groups,_) := Pass.finish parser c | return #[]
  return groups.flatMap List.toArray

/-- Inspect the binding heads of a logical row. Calls and projections
    have no implicit declarations here. The ordinary reader checks the
    selected statements after argument substitution. -/
private def bindingHeads (ts : Array Token) (grouped : Bool) : Array String := Id.run do
  -- A literal prefix belongs to the fragment. A leading hole has no
  -- literal name and can still stand for a type or a supplied role.
  let ts := if !grouped then ts else ts.map fun t =>
    if !t.text.contains '{' then t else
      let root := t.text.takeWhile (· != '{')
      if root.isEmpty then {t with text := "_"}
      else {t with text := root,role := .spelling t.text}
  let start := declarationHead ts
  let word := fun i => (ts[i]?.map Token.text).getD ""
  let head := word start
  let second := word (start+1)
  let c : Cursor := { path := "", tokens := ts, pos := start+1 }
  if second == ":=" || (second == ":" &&
      (word (start+2) == "<eof>" || (Logical.typedInitializer? ts start).isSome)) then
    return #[writtenName ts[start]!]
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
    return if ["=",":=",":"].contains (word (pos+1)) then #[writtenName ts[pos]!] else #[]
  if (Logical.viewInitializer? ts start).isSome then return #[writtenName ts[start+1]!]
  if head == "place" then return bindingNames placeGroup c
  if head == "let" then return bindingNames letGroup c
  if head == "edit" then
    let some arrow := ts.findIdx? (·.text == "->") | return #[]
    return bindingNames letGroup {c with pos := arrow+1}
  if Logical.Calls.reserved.contains head then return #[]
  let stop := Logical.Calls.through ts.size (fun i =>
    Identifier.valid (word i) || (word i).front == '`' || word i == ",") start
  unless word stop == ":=" || (Logical.typedInitializer? ts (stop-1)).isSome do return #[]
  return (ts.extract start stop).map writtenName

/-- Formals and explicit locals reserve lexical names throughout the invocation. -/
def declared (params : Array TemplateFormal) (locals : Array String) :=
  Std.HashSet.ofList (params.toList.map (·.key) ++ locals.toList)

def targets (ts : Array Token) : Array String × Array String :=
  let grouped := ts.any (!·.lexical)
  (bindingHeads ts grouped).foldl (init := (#[],#[])) fun (names,prefixes) head =>
    if grouped && head.contains '{' then
      let key := Family.operandKey (head.takeWhile (· != '{'))
      (names.push key,prefixes.push key)
    else
      let key := Family.bindingName head
      (if key == "_" then names else names.push key,prefixes)

def privateKey (key : String) :=
  Identifier.valid (Source.memberName key) true

def infer (reserved : Std.HashSet String) : List String → List String
  | [] => []
  | k::ks =>
    if privateKey k && !reserved.contains k then
      k :: infer (reserved.insert k) ks
    else infer reserved ks

/-- Walk backwards to find each static binding's next enclosing or
    sibling row. Explicit locals retain their invocation-wide slots. -/
private def lifetimes (reserved : Std.HashSet String) (size : Nat)
    (entries : Array (Array Token × Array String × Array String)) : Option FragmentScopes := Id.run do
  unless entries.any (fun (ts,keys,_) => !keys.isEmpty && ts[0]?.any (·.text == "static")) do return none
  let mut next : List (Nat × Nat) := []
  let mut ranges : Std.HashMap String (List (Nat × Nat)) := {}
  let mut fixed := reserved
  let mut depth := 0
  for n in [:entries.size] do
    let (ts,keys,_) := entries[entries.size-1-n]!
    depth := ts.foldr (fun token n => if token.text == "]" then n+1 else if token.text == "[" then n-1 else n) depth
    let first := ts[0]!
    if depth > 0 then continue
    let i := first.line-1
    let sibling := next.dropWhile (·.1 > first.column)
    let parent := sibling.dropWhile (·.1 == first.column)
    next := (first.column,i) :: parent
    let kind := if first.text == "static" then FamilyDirective.operation ts 0 else ""
    if kind matches "let" | "for" | "expand" then
      let stop := ((if kind == "let" then parent else sibling).head?.map Prod.snd).getD size
      for k in keys do
        if k != "_" && !fixed.contains k then ranges := ranges.insert k ((i,stop)::ranges.getD k [])
    else
      for k in keys do
        fixed := fixed.insert k
        ranges := ranges.erase k
  -- A name live on every row already has its invocation-wide slot.
  let spans := ranges.toArray.filter fun (_,intervals) => intervals != [(0,size)]
  if spans.isEmpty then return none
  let openings := spans.foldl (init := Array.replicate size (0,[])) fun rows (key,intervals) =>
    intervals.foldl (fun plan (first,stop) => plan.modify first fun row => (stop,key :: row.2)) rows
  return some ⟨spans.map (·.1),openings⟩

/-- A formal can supply a name to the caller. Other literal
    roots of declarations in a statement fragment belong to this invocation. -/
def resolve (statements assembly : Bool) (params : Array TemplateFormal) (rows : Array String)
    (written : Option (Array String)) (lines := logicalRows rows) : FragmentLocals :=
  let keys := written.getD #[]
  -- Assembly rows cannot declare local Surface workers.
  if assembly then {keys}
  else if !statements then
    {keys,workers := WorkerSites.collect statements (fun name => Identifier.valid name true) rows lines}
  else
    let reserved := declared params keys
    let inputs := params.filterMap fun f =>
      if f.input matches .text | .capture .constant then some (Source.memberName f.key) else none
    let entries := lines.map (fun ts => (ts,targets ts))
    let keys := keys ++ (infer reserved (entries.flatMap (·.2.1)).toList).toArray
    let roles := Std.HashSet.ofArray ((params.map (·.key) ++ keys).map Source.memberName)
    let scopes? := if keys.isEmpty then none else lifetimes reserved rows.size entries
    {keys, scopes?, prefixes := entries.flatMap (·.2.2), effects := templateEffects inputs lines,
     workers := if roles.isEmpty then #[] else WorkerSites.collect statements roles.contains rows lines}

/-- Check the written columns before any input can replace a token.
    Operand comprehensions have the same column grammar as statement loops. -/
def invalidHead? (formals : Array String) (ts : Array Token) : Option (Token × String) := Id.run do
  let start := declarationHead ts
  let word := fun i => ts[i]?.elim "" Token.text
  if word start == "for" && !(word (start+1) matches "=" | ":=" | ":") then
    if (Pass.finish traversal {path := "",tokens := ts,pos := start+1}).toOption.isNone then
      return some (ts[start]!,"expected traversal binders followed by 'in'")
  for i in [:ts.size] do
    if ts[i]!.text != "static" then continue
    let op := ts[i+1]!
    if i != start && !(i > 0 && (ts[i-1]!.text matches "[" | "(") && (op.text == "for" || op.text == "{")) then continue
    if ts[i+2]?.any (·.text == ":=") then
      if !Family.inputName op.text || formals.contains (Family.roleKey op.text) then
        return some (op,"expected a local name for the static binding")
    else if op.text matches "for" | "expand" then
      let .ok (b,_) := Pass.finish (Family.loopHead false (op.text == "expand")) {path := "",tokens := ts,pos := i}
        | return some (op,"expected distinct static columns followed by 'in'")
      if let some name := b.names.find? (fun n => n != "_" && formals.contains (Family.roleKey n)) then
        return some (op,s!"static column '{name}' is also a template input")
    else if op.text == "bytes" then
      if let some alias := ts[i+3]? then
        unless alias.text matches "<eof>" | "as" do
          return some (alias,"expected 'as' before the local byte name")
    else if !(op.text matches "if" | "else" | "codes" | "table" | ":=" | "=" | ":") then
      return some (op,"expected a literal static directive")
  return none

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

/-- Public defaults can forward a whole name or project a member.
    Both source and archive readers reject synthesized names in the header. -/
def inputNames (src : TemplateSource) (line : Nat) : Except String Unit := do
  unless src.exported && (src.headerText.contains '{' || src.headerText.contains '`') do return
  let ts ← lex src.file src.headerText line
  let ts := ts.map fun t => if t.text.front == '`' then {t with role := .composed []} else t
  let joined := fun (t : Token) => (!t.lexical || t.text.contains '{') && !Core.ByteLiterals.quoted t.text &&
    (!Family.inBraces t.text || (Family.unbraced t.text).contains '{')
  if let some t := (rowTemplate ts).find? joined then
    failAt src.file t.toSite "S_SYNTAX"
      "Public inputs need a literal name or a whole name input. Compute a name in the body."

private inductive PublicRoot where
  | argument | value | constant | member | localDefault
  deriving BEq

/-- A run-time place cannot supply a static value or a declaration.
    Only textual operands can select a catalog or constructor. -/
private def refers (inputs : Std.HashMap String PublicRoot) (p : TemplateFormal) (name : String)
    (projection := false) : Bool :=
  match inputs[slotName name]? with
  | none => false
  | some .value => (p.input matches .capture (.value _) | .capture .place)
  | some .constant => p.input.captured && !projection
  | some .localDefault => !projection
  | some _ => true

/-- A free selector could name a private byte layout. Keep a length,
    a numeric property, or a column from a supplied catalog member. -/
private def inputProjection (inputs : Std.HashMap String PublicRoot) (p : TemplateFormal)
    (root member : String) : Bool :=
  refers inputs p root true && (member == "len" ||
    (p.input matches .capture .constant | .capture (.value (some _))) &&
      ((NumericMember.named? member).isSome || inputs[slotName root]? == some .member))

/-- An escaped operand retains its lexical slot even in a grouped expression. -/
private def inputKey (t : Token) :=
  if t.role matches .declared .. then Family.bindingName t.text else slotName t.text

/-- Expressions use only inputs from this header and literal values. -/
private def inputExpression (inputs : Std.HashMap String PublicRoot) (p : TemplateFormal) : Expr → Bool
  | .literal .. | .boolean .. => true
  | .name t => t.isDecimal || refers inputs p (inputKey t)
  | .field (.name t) member => inputProjection inputs p (inputKey t) member.text
  | .index (.name t) _ index => refers inputs p (inputKey t) true && inputExpression inputs p index
  | .unary _ x => inputExpression inputs p x
  | .binary _ x y => inputExpression inputs p x && inputExpression inputs p y
  | .call t args =>
    let callable := match inputs[inputKey t]? with
      | some root => root == .argument
      | none => !(t.role matches .declared ..) && Core.primitiveConversion t.text
    callable && args.attach.all (fun a => inputExpression inputs p a.val)
  | _ => false
decreasing_by
  all_goals first | decreasing_tactic | have := Array.sizeOf_lt_of_mem a.property; simp_wf; omega

/-- Only inputs and builtins supply the names in a public default. -/
private def publicValue (inputs : Std.HashMap String PublicRoot) (p : TemplateFormal) (s : String) : Bool := Id.run do
  if s == "..0" then return p.input matches .capture (.value (some _))
  if p.input.captured && (s matches "true" | "false") then return true
  if s == "[]" || (number.value? s).isSome then return true
  if Core.ByteLiterals.quoted s then return ((lex "" s 1).toOption.map Array.size) == some 2
  let supplied := fun name => inputs[slotName name]? == some .argument
  if Family.inBraces s then return refers inputs p s
  if s.contains '(' || s.front.isDigit || s.front == '-' then
    let .ok ts := lex "" s 1 | return false
    let tokens := ts.pop.map Token.text
    let terms := if tokens[0]? == some "(" && tokens.back? == some ")" then
      tokens.extract 1 (tokens.size-1) else tokens
    match terms.toList with
    | [name,"(",")"] | [name,"(","..",")"] | [name,"(","..","0",")"] => return supplied name
    | _ => pure ()
    let ts := if s.contains '`' then ts.map (fun t => {t with role := t.callKey.role}) else ts
    let .ok (e,_) := Pass.finish (expression <* expect "<eof>") {path := "",tokens := ts} | return false
    return inputExpression inputs p e
  if s.endsWith "[]" then return supplied (s.dropRight 2)
  match s.splitOn "::" with
  | [book,key] =>
    if !supplied book then return false
    if key == "*.len" then return true
    let parts := key.splitOn "."
    return parts.length ≤ 2 && parts.all Source.validMember
  | [key] =>
    if Source.validMember key then return refers inputs p key
    let [root,member] := key.splitOn "." | return false
    return Source.validMember member && inputProjection inputs p root member
  | _ => return false

/-- A type may refer to an entire input later in the same header. -/
private def publicType (names : Thunk Substitution.Bindings) (ty : String) : Bool := Id.run do
  if ty.contains ':' then return false
  unless ty.contains '.' do return true
  let .ok tokens := lex "" ty 1 | return false
  let ts := rowTemplate tokens
  let input := fun (t : Token) => names.get.contains (slotName t.text)
  for t in ts, i in [:ts.size] do
    if t.text == "." && (ts[i-1]?.any input || ts[i+1]?.any input) then return false
  return true

def publicInputIssue? (exported : Bool) (args : Array TemplateFormal) : Option String := Id.run do
  unless exported do return none
  let slot := fun key => "{" ++ Family.unbraced key ++ "}"
  let names : Thunk Substitution.Bindings := Core.deferredIndex fun _ =>
    .ofList (args.toList.filterMap fun q => if q.input.captured then none else some (q.key,slot q.key))
  let constructors := Core.deferredIndex fun _ => Std.HashSet.ofList (args.toList.flatMap fun p =>
    match p.input with
    | .capture (.value (some ty)) => (typeRoots [TypeNames.expandNotation (Substitution.text ty.val names.get)]).map Family.roleKey
    | _ => [])
  let mut inputs : Std.HashMap String PublicRoot := {}
  let mut statics : Substitution.Bindings := {}
  for p in args do
    if let .capture (.value (some ty)) := p.input then
      unless publicType names ty.val do
        return some s!"Name the complete type of {p.key} or supply its width as an input."
      if !statics.isEmpty && !Identifier.valid ty.val then
        let static := fun (n : String) =>
          (n.splitOn ".").any (fun part => inputs[slotName part]? == some .constant)
        if (typeRoots [TypeNames.expandNotation (Substitution.text ty.val statics)]).any static then
          return some s!"Use a distinct name for a static operand and the type of {p.key}."
    if let some raw := p.default? then
      unless publicValue inputs p raw do
        return some s!"Public default {p.key} must use literals, builtins or earlier inputs. Supply a named policy as an argument."
    let root : PublicRoot := match p.input with
      | .capture .constant => .constant
      | .capture _ => .value
      | .text => match p.default? with
        | none => .argument
        | some raw =>
          if let some prior := inputs[slotName raw]? then prior else
          if (Codes.parts? raw).isSome then .member else .localDefault
    if !p.input.captured && root != .argument && constructors.get.contains (Family.roleKey p.key) then
      return some s!"Supply the complete type {p.key} as an argument."
    if root == .constant then
      statics := (if statics.isEmpty then names.get else statics).insert p.key (slot p.key)
    inputs := inputs.insert p.key root
  return none

/-- Derive the same bindings and effects in source and in a package. -/
def prepare (src : TemplateSource) (args : Array TemplateFormal) (written : Option (Array String))
    (site : Site) : Except String DeclarationFamily := do
  inputNames src site.line
  if let some problem := publicInputIssue? src.exported args then failAt src.file site "S_SYNTAX" problem
  let first := src.firstLine-1
  validate src.file (FamilyBody.make first (first+src.body.size) src.indent src.body) src.assembly
  if src.statements && (src.body.filter bodyMarker).size > 1 then
    failAt src.file site "S_SYNTAX" "a fragment can contain only one ..body"
  let rows := FragmentLocals.logicalRows src.body
  let heads := directiveRows rows
  let operands := operandRoles args rows heads
  let bad := heads.findSome? (FragmentLocals.invalidHead? (args.map (Family.roleKey ·.key)))
  if let some (t,msg) := bad <|> operands.error? then
    failAt src.file (Site.atPosition (first+t.line) t.column) "S_SYNTAX" msg
  let locals := FragmentLocals.resolve src.statements src.assembly args src.body written rows
  return {toTemplateSource := src, parameters := args, locals, operandData := ⟨.pure operands,rfl⟩}

def restore (src : TemplateSource) : Except String DeclarationFamily := do
  if src.signature?.isSome then return {toTemplateSource := src, parameters := #[]}
  let (name,args,locals) ← DeclarationFamily.readLine (DeclarationFamily.reader src.statements src.assembly src.exported)
    src.file src.headerText (src.sourceSite?.elim (src.firstLine-1) (·.2.1))
  prepare src args locals name.toSite

def publish (path : String) (lines : Array String) (statements : Bool) (s : State) : Except String State := do
  let first := s.pos+1
  let row := lines[s.pos]!
  let asm := FamilyDirective.assembly row.toSubstring
  let exported := FamilyDirective.starts row.toSubstring "pub"
  let head := FamilyBody.group lines s.pos
  let (n,args,locals) ← DeclarationFamily.readLine (DeclarationFamily.reader statements asm exported) path head.2 first
  if s.families.contains n.text then failAt path n.toSite "S_SYNTAX" s!"duplicate family '{n.text}'"
  let body ← FamilyBody.read path lines head.1 asm
  let src : TemplateSource :=
    { headerText := head.2, body := body.rows, file := path, firstLine := body.first+1,
      sourceSite? := if body.first == first then none else some (path,first,1),
      indent := body.indent, statements, arithmetic := s.arithmetic,
      assembly := asm, exported, roles := s.roles }
  let family ← prepare src args locals n.toSite
  return {s with pos := body.stop, families := s.families.insert n.text family}

def visit (path : String) (lines : Array String) (hidden : Std.HashSet Nat) (s : State) : Except String State := do
  if hidden.contains (s.pos+1) then return {s with pos:=s.pos+1}
  let row := lines[s.pos]!.toSubstring
  -- The expansion pass checks the selector in its lexical scope.
  if FamilyDirective.selection row then
    let (_,first) ← StaticBlock.header path lines s.pos
    return {s with pos := FamilyBody.limit lines first}
  if FamilyDirective.defines row then
    publish path lines (FamilyDirective.statement row) s
  else
    let mode := arithmeticMode? row
    return {s with pos := s.pos+1, arithmetic := mode.getD s.arithmetic, roles := s.record lines[s.pos]!}

def run (path : String) (lines : Array String) (hidden : Std.HashSet Nat) (s : State := {}) :
    Except String DeclarationFamilies := do
  if s.pos < lines.size then run path lines hidden (← visit path lines hidden s) else return s.families
partial_fixpoint

/-- Discovery and local expansion read the same provider. -/
structure Document where
  lines : Array String
  hidden : Std.HashSet Nat
  definitions : Thunk (Except String DeclarationFamilies)

def document (path source : String) : Document :=
  let lines := Source.Comments.templateRows source
  let hidden := Source.Comments.templateMask lines
  ⟨lines,hidden,Thunk.mk fun _ => run path lines hidden⟩

abbrev Providers := Std.DHashMap String fun path => (src : String) × {d // d = document path src}

/-- A replacement under the same path gets its own input and mask. -/
def Providers.read (_ : Providers) (path source : String) := document path source

private def saved (docs : Providers) (path source : String) : Document :=
  match docs.get? path with
  | some ⟨src,d⟩ => if src = source then d.val else document path source
  | none => document path source

@[csimp] private theorem read_eq : Providers.read = saved := by
  funext docs path source
  unfold Providers.read saved
  cases docs.get? path with
  | none => rfl
  | some p =>
    obtain ⟨src,d⟩ := p
    simp only
    split
    · subst source
      exact d.property.symm
    · rfl

/-- Local definitions shadow the importing environment. -/
def Document.scope (d : Document) (imports : TemplateScope) : Except String TemplateScope := do
  if d.lines.any (fun line => FamilyDirective.defines line.toSubstring) then
    return imports.extend (← d.definitions.get)
  else return imports

end Collection

/-- A declaration family contributes code only when instantiated in a module.
    Its parameters occupy complete symbols or explicit name interpolations. -/
def declarationFamilies (path source : String) : Except String DeclarationFamilies :=
  (Collection.document path source).definitions.get

end Vive.Surface.Frame
