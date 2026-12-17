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

private def bindingCommands := ["static","for","using","place","let","edit","view"]

/-- Select only the grammatical head. Declaration names must retain
    their literal roots, even when they contain an argument hole. -/
private def selectedHeads (env : Substitution.Bindings) (ts : Array Token) := Id.run do
  let start := Logical.Calls.inlineStart ts 0 (ts.size-1)
  let some first := ts[start]? | return ts
  let some second := ts[start+1]? | return ts
  if second.text matches "=" | ":=" | ":" | "<eof>" then return ts
  -- Until projection selects a column, its word is either open or
  -- represented by the fragment's private slot.
  let pending := fun key => (env[key]?).any fun name =>
    name == key || name.startsWith privateStem || privateName name
  let possible := fun (t : Token) (word : String) =>
    pending t.text || (t.text.contains '{' && word.startsWith (t.text.takeWhile (· != '{')) &&
      (t.text.splitOn "{").tail.any fun p => pending (p.takeWhile (· != '}')))
  let op := bindName env first.text
  let known := bindingCommands.contains op
  unless known || possible first "static" do return ts
  let set := fun (row : Array Token) i text => row.modify i fun t => {t with text}
  let row := if known then set ts start op else ts
  if known && op != "static" then
    if op != "for" then return row
    let sep := Family.loopSeparator? ts (start+1) (fun t => bindName env t.text == "in")
    return sep.elim row fun i => set row i "in"
  if ts[start+2]?.any (·.text == ":=") then return row
  let kind := bindName env second.text
  if known && kind == "bytes" then
    let row := set row (start+1) kind
    if ts[start+3]?.any (fun t => bindName env t.text == "as") then return set row (start+3) "as"
    return row
  let loop := kind matches "for" | "expand"
  unless loop || possible second "for" || possible second "expand" do return row
  let sep := Family.loopSeparator? ts (start+2) fun t => bindName env t.text == "in" || possible t "in"
  let some i := sep | return if loop && known then set row (start+1) kind else row
  -- A binder can name a literal prefix in the directive itself.
  -- Wait for that command before assigning the binder a private slot.
  unless known && loop && bindName env ts[i]!.text == "in" do
    -- A pending separator must leave a possible list, catalog or range.
    -- A comparison uses the preceding word as an operand.
    unless ts[i+1]?.any (fun t => Family.namedSource t.text || t.text.contains '{' ||
        t.text == "[" || t.text == "(" || t.text.front.isDigit || Family.rangeMark t) do return ts
    let parts := [first,second,ts[i]!]
    for t in ts.extract (start+2) i do
      if parts.any (fun p => p.text.startsWith (t.text ++ "{")) then return ts
  return set (set (set ts start "static") (start+1) (if loop then kind else "for")) i "in"

/-- Inspect the binding heads of a logical row. Calls and projections
    have no implicit declarations here. The ordinary reader checks the
    selected statements after argument substitution. -/
private def bindingHeads (ts : Array Token) (grouped : Bool) : Array String := Id.run do
  -- A literal prefix belongs to the fragment. A leading hole has no
  -- literal name and can still stand for a type or a supplied role.
  let ts := if !grouped then ts else ts.map fun t =>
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

@[inline] private def headTargets (names : Std.HashMap String Bool) (tokens : Array Token)
    (env? : Option Substitution.Bindings) : Array Token × Array String :=
  let ts := rowTemplate tokens
  let ts := env?.elim ts fun env => selectedHeads env ts
  let keys := (bindingHeads ts (ts.size != tokens.size)).map fun key =>
    let name := Source.memberName key
    if key.front == '`' && (ts[0]?.any (·.text == "static") || names.contains key || names.getD name false) then key
    else DeclarationFamily.placeKey name
  (ts, keys)

def targets (names : Std.HashMap String Bool) (tokens : Array Token)
    (env? : Option Substitution.Bindings := none) :=
  (headTargets names tokens env?).2

def privateKey (key : String) :=
  Identifier.valid (Source.memberName key) true

def infer (reserved : Std.HashMap String Bool) : List String → List String
  | [] => []
  | k::ks =>
    if privateKey k && k != "_" && !reserved.contains k then
      k :: infer (reserved.insert k false) ks
    else infer reserved ks

def suppliedHead (reserved commands : Std.HashMap String Bool) (ts : Array Token) (fixed : Array String) :=
  let i := Logical.Calls.inlineStart ts 0 (ts.size-1)
  let word := fun i => (ts[i]?.map Token.text).getD ""
  let head := word i
  let second := word (i+1)
  let supplied := fun j (keywords : List String) =>
    let name := word j
    name == "{" || commands.getD name false ||
      (word (j+1) == "{" && keywords.any (·.startsWith name))
  !(second matches "=" | ":=" | ":" | "<eof>") &&
    (supplied i bindingCommands || (head == "static" && word (i+2) != ":=" && supplied (i+1) ["for","expand","bytes"]) ||
      (head == "static" && second == "bytes" && supplied (i+3) ["as"]) ||
      ((head == "for" || (head == "static" && (second == "for" || second == "expand"))) &&
        -- A selector cell may itself be named `in`.
        fixed.isEmpty)) &&
    -- Explicit locals and supplied names need no new binding.
    (rowTemplate ts).any fun t =>
      let name := t.text.takeWhile (· != '{')
      privateKey name && !reserved.contains name

/-- Composed keywords can occupy several tokens. The first binder
    and a required name after a comma or inside a tuple may be called in. -/
private def commandEnd (ts : Array Token) (start : Nat) (literalIn stopAtList := true) :=
  let next := fun i => if i < ts.size then (Template.entry ts i).1 else i
  let first := next (next start)
  (Logical.Layout.Line.firstIndex? ts (fun i t =>
    t.text == ":=" || stopAtList && t.text == "[" || literalIn && t.text == "in" && first < i &&
      !Logical.Calls.nameFollows ts[i-1]!) 0).getD ts.size

/-- Earlier columns in the fragment can themselves supply command words. -/
def commandNames (reserved : Std.HashMap String Bool) (rows : Array (Array Token × Array String)) :=
  rows.foldl (init:=reserved) fun commands (ts,keys) =>
    let start := Logical.Calls.inlineStart ts 0 (ts.size-1)
    let head := ts[start]!.text
    if head != "static" && !commands.getD head false && !Template.starts ts start then commands
    else if !keys.isEmpty then keys.foldl (fun names key => names.insert key true) commands
    else
      -- When the separator is still a parameter, keep the candidate
      -- columns before the selector. They may introduce nested heads.
      ts.foldl (fun names t => names.insert t.text true) commands (start := start+1)
        (stop := commandEnd ts start)

def prepareHead (reserved commands : Std.HashMap String Bool) (row : Array Token × Array String) : FragmentHead :=
  {names := row.2, tokens? := if suppliedHead reserved commands row.1 row.2 then some row.1 else none}

def readHead (reserved : Std.HashMap String Bool) (env : Substitution.Bindings) (head : FragmentHead) :=
  head.tokens?.elim head.names (fun ts => targets reserved ts (some env))

/-- Identity entries distinguish pending column words from literals.
    Keep the actual argument when it is already available. -/
def commandInputs (heads : FragmentHeads) (env : Substitution.Bindings) :=
  heads.commands.foldl (fun m name =>
    if m.contains name || !privateKey (Family.unbraced name) then m else m.insert name name) env

def select (heads : FragmentHeads) (env : Substitution.Bindings) :=
  let found := heads.rows.flatMap (readHead heads.reserved (commandInputs heads env))
  heads.written ++ (infer heads.reserved found.toList).toArray

/-- Walk backwards to find each static binding’s next enclosing or
sibling row. An inferred place can shadow a protected input in its
own block. Explicit locals always keep their invocation-wide slots. -/
private def lifetimes (reserved : Std.HashMap String Bool) (size : Nat)
    (entries : Array (Array Token × Array String)) : Array (String × List (Nat × Nat)) := Id.run do
  let inputs := reserved.fold (init := []) fun names key _ =>
    if key.front == '`' || key.front == '{' then Family.roleKey key :: names else names
  unless entries.any (fun (ts,keys) => !keys.isEmpty && (ts[0]?.any (·.text == "static") ||
    !inputs.isEmpty && keys.any (fun k => inputs.contains (Family.roleKey k)))) do return #[]
  let mut next : List (Nat × Nat) := []
  let mut ranges : Std.HashMap String (List (Nat × Nat)) := {}
  let mut fixed := reserved
  let mut depth := 0
  for n in [:entries.size] do
    let (ts,keys) := entries[entries.size-1-n]!
    depth := ts.foldr (fun token n => if token.text == "]" then n+1 else if token.text == "[" then n-1 else n) depth
    let first := ts[0]!
    if depth > 0 || first.text == "<eof>" then continue
    let i := first.line-1
    let sibling := next.dropWhile (·.1 > first.column)
    let parent := sibling.dropWhile (·.1 == first.column)
    next := (first.column,i) :: parent
    let ts := if first.text == "static" && (keys.isEmpty || keys.contains "_" || Template.starts ts 1) then rowTemplate ts else ts
    let kind := if first.text == "static" then FamilyDirective.operation ts 0 else ""
    if kind matches "let" | "for" | "expand" then
      let stop := ((if kind == "let" then parent else sibling).head?.map Prod.snd).getD size
      -- Wrapped columns and a tuple with both spellings can use a
      -- fresh slot inferred elsewhere. Read the written binder words
      -- before the full tuple is checked under argument substitution.
      let wrapped := if !keys.isEmpty && !keys.contains "_" then #[] else
        let raw := if kind == "let" then ts.extract 1 2 else
          ts.extract 2 ((Family.loopSeparator? ts 2 (·.text == "in")).getD 2)
        raw.filterMap fun t =>
          let bare := Family.unbraced t.text
          -- A bare private column can shadow a quoted input inside
          -- this block. Give its supplied hole a lifetime of its own.
          if t.text.front == '{' && reserved.contains ("`" ++ bare ++ "`") &&
              (keys.contains bare || (ranges.getD bare []).head?.any (·.1 < stop)) then some t.text
          else if !privateKey bare || keys.contains bare || (Family.explicit? reserved bare).isSome then none else some bare
      for k in keys ++ wrapped do
        if k != "_" && !fixed.contains k then ranges := ranges.insert k ((i,stop)::ranges.getD k [])
    else
      for k in keys do
        if !fixed.contains k && inputs.contains (Family.roleKey k) then
          let stop := (parent.head?.map Prod.snd).getD size
          ranges := ranges.insert k ((i,stop)::ranges.getD k [])
        else
          fixed := fixed.insert k false
          ranges := ranges.erase k
  let intervals := ranges.toArray
  -- If the source only names slots directly, a word introduced
  -- before its first use and retained until the last row needs no
  -- distinct snapshot. No nested call can request it implicitly.
  if !inputs.isEmpty || reserved.values.any id || intervals.isEmpty ||
      !intervals.all (·.2.head?.any (·.2 == size)) then return intervals
  let mut earlier : Std.HashSet String := {}
  for (ts,_) in entries do
    for t in ts do
      if t.text matches "expand" | ".." | "{" then return intervals
      let key := Source.memberName t.text
      if (ranges[key]?.bind List.head?).any (fun p => t.line-1 < p.1) then
        earlier := earlier.insert key
  return intervals.filter fun slot => slot.1.front == '`' || earlier.contains slot.1

/-- A supplied grammatical head can introduce a private role that
was unknown at collection. Locate those binders under the call’s
inputs when one could shadow a protected spelling. -/
def atCall (f : DeclarationFamily) (env : Substitution.Bindings) : FragmentLocals :=
  match f.locals.selected? with
  | none => f.locals
  | some heads =>
    if !f.parameters.any (fun p => (p.key.front == '`' || p.key.front == '{') && env.contains (Family.roleKey p.key)) then f.locals else
      let env := commandInputs heads env
      let entries := (logicalRows f.body).map fun ts => headTargets heads.reserved ts (some env)
      {f.locals with spans := lifetimes heads.reserved f.body.size entries}

/-- A formal can supply a name to the caller. Other literal
    roots of declarations in a statement fragment belong to this invocation. -/
def resolve (statements assembly : Bool) (params : Array TemplateFormal) (rows : Array String)
    (written : Option (Array String)) : FragmentLocals :=
  let keys := written.getD #[]
  -- Assembly rows cannot declare local Surface workers.
  if assembly then {keys}
  else if !statements then
    let inputs := params.map (fun f => Source.memberName f.key)
    {keys,workers := WorkerSites.declarations rows inputs}
  else
    let reserved := declared params keys
    let lines := logicalRows rows
    let inputs := params.filterMap fun f =>
      if (f.input matches .text | .capture .constant) && f.key.front != '{' then some (Source.memberName f.key) else none
    let entries := lines.map (fun ts => (ts,targets reserved ts))
    let commands := commandNames reserved entries
    let plan := entries.map (prepareHead reserved commands)
    let dynamic := plan.filterMap (·.tokens?)
    let selected? := if !dynamic.isEmpty then
      -- A literal `in` ends the head unless an input or column can supply it.
      let separator := !commands.contains "{in}" && (Family.explicit? commands "in").isNone
      let words := dynamic.foldl (fun (words : Std.HashSet String) ts =>
        ts.foldl (fun out t => out.insert (Source.memberName t.text)) words
          (stop := commandEnd ts 0 separator false)) {}
      let stop := Analysis.Indexed.foldlArray params 0 fun stop i f =>
        if f.default?.isSome && words.contains (Family.roleKey f.key) then i+1 else stop
      let pending := commands.fold (init:=#[]) fun out name _ =>
        if words.contains (Family.roleKey name) then out.push name else out
      some {written := keys, reserved, stop, rows := plan, commands := pending : FragmentHeads}
    else none
    let keys := keys ++ (infer reserved (plan.flatMap (·.names)).toList).toArray
    let roles := Std.HashSet.ofArray <| (params.map fun f => Family.roleKey f.key) ++
      keys.filterMap (fun key => if key.front == '`' then some (Family.roleKey key) else none)
    let spans := match selected? with
      | none => if keys.isEmpty then #[] else lifetimes reserved rows.size entries
      | some heads =>
        let env := commandInputs heads {}
        let scopes := entries.mapIdx fun i row =>
          (plan[i]?.bind (·.tokens?)).elim row fun ts => headTargets reserved ts (some env)
        lifetimes reserved rows.size scopes
    {keys, selected?, spans, workers := if roles.isEmpty && keys.isEmpty then #[] else WorkerSites.collect roles.contains inputs rows lines (some commands)}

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
  let locals := FragmentLocals.resolve statements asm args body.rows locals
  let family : DeclarationFamily :=
    { parameters := args, body := body.rows, file := path, firstLine := body.first+1,
      sourceSite? := if body.first == first then none else some (path,first,1),
      indent := body.indent, statements, arithmetic := s.arithmetic, literal := body.literal.forMode asm,
      locals, assembly := asm, exported, roles := s.roles }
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
