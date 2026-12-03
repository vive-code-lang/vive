-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Headers
import Vive.Surface.Frame.Module
import Vive.Source.Targets

namespace Vive.Surface

open Parser

/-- Operation declarations use a separate role grammar. Find their balanced end once
    and retain the original token identities for elaboration with a checked provider. -/
private def balancedEnd (open_ close : String) : Parse Nat := do
  let c ← get
  let mut depth := 0
  for i in [c.pos:c.tokens.size] do
    let t := c.tokens[i]!
    if t.text == open_ then depth := depth+1
    if t.text == close then
      depth := depth-1
      if depth == 0 then return i+1
    if t.text == "<eof>" then syntaxError t s!"expected {close}, found <eof>"
  syntaxError (← peek) s!"expected {close}"

private def skipBalanced (l r : String) : Parse Unit := do
  unless (← peek).text == l do syntaxError (← peek) s!"expected {l}, found {(← peek).text}"
  let pos ← balancedEnd l r
  modify fun c => {c with pos}

private def operationTail (start : Nat) : Parse FunctionDecl := do
  unless (← peek).text == "else" do skipBalanced "{" "}"
  if ← accept "else" then skipBalanced "{" "}"
  -- The operation parser reports its first invalid token, including a trailing semicolon.
  discard <| accept ";"
  let c ← get
  return {body := .operation (c.tokens.extract start c.pos)}

private def functionDecl (isPublic : Bool) (start : Nat) (role : ModuleRole) : Parse FunctionDecl := do
  if ← accept "=" then
    let target ← reference
    unless target.text.contains '.' do parseError target "S_FORWARD" "forwarding requires a direct imported public function"
    let c ← get
    let close ← balancedEnd "(" ")"
    if ["{","else"].contains (c.tokens[close]?.map (·.text) |>.getD "") then
      skipBalanced "(" ")"
      return ← operationTail start
    expect "("
    let mut bindings := #[]
    let mut formals : Std.HashSet String := {}
    unless ← accept ")" do
      repeat
        let formal ← identifier
        if formals.contains formal.text then duplicate formal "duplicate forwarding binding"
        formals := formals.insert formal.text
        expect ":"
        let t ← peek
        if t.text == "-" then parseError t "S_FORWARD" "forwarding bindings require unsigned scalar literals"
        let v ← expression
        unless v matches .boolean .. | .literal .. do parseError t "S_FORWARD" "forwarding bindings require scalar literals"
        bindings := bindings.push (formal,v)
        unless ← accept "," do break
      expect ")"
    expect ";"
    return {body := .forwarding target bindings}
  let typeParameters ← if ← accept "[" then do
    let at_ ← peek
    unless role != .interface do
      parseError at_ "S_UNSUPPORTED" "numeric template headers require a Source definition"
    let binder ← identifier
    unless ← accept "]" do
      parseError (← peek) "S_UNSUPPORTED" "numeric template headers require exactly one type parameter"
    pure #[binder]
  else pure #[]
  if typeParameters.isEmpty && (← peek).text == "(" then
    let c ← get
    let close ← balancedEnd "(" ")"
    if c.tokens[close]?.any (·.text == "=") then
      skipBalanced "(" ")"; expect "="; discard reference; skipBalanced "(" ")"
      return ← operationTail start
  let params ← parseParams isPublic
  let result ← if ← accept "->" then some <$> typeRef else do
    unless !isPublic && role != .interface && typeParameters.isEmpty &&
        params.all (fun p => p.mode == .value) && (← peek).text == "{" do
      parseError (← peek) "S_UNSUPPORTED" "an explicit return contract is required"
    pure none
  if let some binder := typeParameters[0]? then
    for p in params do
      unless p.mode == .value && p.type.isSome do
        parseError p.name "S_UNSUPPORTED" "numeric template parameters require explicit contracts and value access"
    unless (match result with
        | some (.named ty) => ty.text == binder.text || ty.text == "Bool"
        | _ => false) do
      parseError binder "S_UNSUPPORTED" "numeric template result must be its type parameter or intrinsic Bool"
    unless (← peek).text == "{" do
      parseError (← peek) "S_UNSUPPORTED" "numeric template headers require an ordinary body without effects or provider binding"
  let effectStart ← peek
  let effects ← parseEffects
  let exits ← if role == .interface then parseExits else pure #[]
  if role != .interface && effects.isSome && ["=",";"].contains (← peek).text then
    parseError effectStart "S_EFFECT" "effect annotations require an ordinary function body"
  let mut f : FunctionDecl := {typeParameters,params,result,effects,exits}
  if ← accept "=" then
    let target ← identifier
    let mut args := #[]
    if ← accept "[" then
      args ← commaList identifier
      expect "]"
    expect ";"
    f := {f with body := .provider target args}
  else if !(← accept ";") then
    let opening ← peek
    let statements ← block
    let c ← get
    f := {f with body := .statements statements,bodySpan := some (opening,c.tokens[c.pos-1]!)}
  return f

/-- Value callers can use a place procedure's single-word contract without
    elaborating its body. They materialize detached words for writable inputs. -/
def valueSignature? (d : Source.Declaration) : Option Decl := do
  let p ← d.procedure
  let site := Site.atPosition d.header.number d.header.column
  guard (Identifier.valid p.name)
  let sig ← Frame.valueFunction? p.frame
  let params := (sig.params.zip sig.modes).map fun ((n,ty),mode) =>
    {name := site.token n, mode, type := some (.named (site.token ty.spelling)) : ParamDecl}
  let fn := {params,result := some (.named (site.token sig.result.spelling)),body := .framed p d.body : FunctionDecl}
  return {name := site.token p.name, isPublic := !d.isPrivate, value := .function fn}

private def framedFunction (path : String) : Parse (Token × DeclValue) := do
  let site ← peek
  let frame ← Frame.parseDeclaration path (some path)
  let d ← liftM <| frame.lower path (some path)
  let some f := valueSignature? d |
    parseError site "S_SIGNATURE" "expected a live word/view frame with one Word result"
  return (f.name,f.value)

structure ModuleParts where
  values : ParsedModule
  places : Frame.Pending

private def parseParts (path : String) (tokens : Array Token) (role : ModuleRole) (file : Option String) (mixed : Bool) :
    Except String ModuleParts := do
  let parse : Parse ModuleParts := do
    expect "module"
    let name ← reference; expect ";"
    let mut imports := #[]
    let mut places : Frame.Pending := {unit := {file},ordinary := true}
    while (← peek).text == "import" do
      if mixed && (← peekAt 1).text.startsWith "\"" then
        places ← Frame.readDeclaration places true
        continue
      let site ← take
      let path ← reference
      let alias ← if ← accept "as" then identifier else pure {path with text := (path.text.splitOn ".").getLast!}
      expect ";"; imports := imports.push ⟨path,alias⟩
      if mixed then
        let line : Source.Line := ⟨site.line,["import",path.text,"as",alias.text],file,site.column⟩
        places := places.add {header := line}
    if mixed || !imports.isEmpty || role == .implementation then modify fun c => {c with collectedCalls := some []}
    let mut declarations := #[]
    let mut seen : Std.HashSet String := {"Bool"}
    let scalarRecords := (← get).tokens.any (fun t => ["domain","sum"].contains t.text)
    while (← peek).text != "<eof>" do
      let cursor ← get
      let start := cursor.pos
      if mixed && Frame.placeDeclaration cursor.tokens start scalarRecords then
        let first := places.unit.declarations.size
        places ← Frame.readDeclaration places true
        for i in [first:places.unit.declarations.size] do
          let d := places.unit.declarations[i]!
          let some n := (d.procedure.map (Source.Targets.name ·.name)) <|> Frame.TypeNames.declared? d | continue
          if seen.contains n then duplicate cursor.tokens[start]! s!"duplicate declaration {n}"
          seen := seen.insert n
        continue
      let isPublic ← accept "pub"
      let head ← peek
      if head.text == "import" then parseError head "S_IMPORT" "imports must precede declarations"
      let mut openBody : Option Token := none
      let (n,decl) ← match head.text, role with
        | "proc", _ => do
          if (← peekAt 1).text != "(" then framedFunction path
          else
            let n ← identifier
            pure (n,.function (← functionDecl isPublic start role))
        | "domain", _ => do discard take; let n ← identifier; pure (n,← parseDomain n)
        | "record", _ => do discard take; let n ← identifier; pure (n,← parseRecord n)
        | "sum", _ => do discard take; let n ← identifier; pure (n,← parseSum n)
        | "resource", _ => do
          discard take; let n ← identifier
          let finalizer ← if ← accept "using" then some <$> identifier else pure none
          expect ";"; pure (n,.resource finalizer)
        | "implements", .implementation => do
          discard take; let n ← identifier; let ps ← namesInParens
          openBody := some (← peek)
          pure (n,.implements ps (← block))
        | _, _ => do
          if head.text == "core" && (← peekAt 1).text == "{" then
            if isPublic then parseError head "S_UNSUPPORTED" "checked Core projection groups must remain private"
            discard take; expect "{"
            let members ← commaList identifier
            expect "}"; expect "->"; let ty ← typeRef; expect ";"
            pure (head,.projection members ty)
          else
            if reserved head.text then parseError head "S_UNSUPPORTED" "declaration is outside scalar-0"
            let n ← identifier
            pure (n,.function (← functionDecl isPublic start role))
      let entries := match decl with | .projection ms _ => ms | _ => #[n]
      for entry in entries do
        if seen.contains entry.text then duplicate entry s!"duplicate declaration {entry.text}"
        seen := seen.insert entry.text
      let c ← get
      let last := c.tokens[c.pos-1]!
      let bodySpan := match decl with
        | .function f => f.bodySpan
        | _ => openBody.map (·,last)
      declarations := declarations.push {name := n,isPublic,value := decl,span := (c.tokens[start]!,last),bodySpan}
    let c ← get
    let values := {name,imports,declarations,statementHeads := c.statementHeads,
                   calledValues := c.collectedCalls.getD [] : ParsedModule}
    return {values,places}
  return (← Pass.finish parse {path,tokens,recordHeads := true}).1

private def valueTokens (path source : String) (places := false) : Except String (Array Token) := do
  match lex path source 1 with
  | .ok ts => pure ts
  | .error e => do
    let ts ← lexMixed path source 1
    unless ts.any (·.text == "proc") || (places && Frame.typedHeads ts) do throw e
    pure ts

def parseModule (path source : String) (role : ModuleRole := .source) : Except String ParsedModule := do
  return (← parseParts path (← valueTokens path source) role (some path) false).values

def readModuleParts (path source : String) (file : Option String := none) (role : ModuleRole := .source) :
    Except String ModuleParts := do
  if Frame.explicitModule source then
    let (name,places) ← Frame.readModule path source file
    return {values := {name := (Site.atPosition 1 1).token name,imports := #[],declarations := #[]},places}
  parseParts path (← lexFrame path source 1) role file true

/-- Classify and parse a captured file from the same token stream. -/
def readGraphUnit (label source file : String) : Except String (ParsedModule × Option Frame.Pending) := do
  if Frame.explicitModule source then
    let p ← readModuleParts label source (some file)
    return (p.values,some p.places)
  let ts ← valueTokens label source true
  let typed := Frame.typedHeads ts
  let p ← parseParts label ts .source (some file) typed
  let frame := {p.places with sourceModule := some p.values.name.text}
  return (p.values,if typed then some frame else none)

end Vive.Surface
