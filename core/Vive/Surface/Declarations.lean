-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Declarations
import Vive.Surface.Frame.Module
import Vive.Source.Targets

namespace Vive.Surface

private def signedNumber : Parse Int := do
  let neg ← accept "-"
  let n : Int := Int.ofNat (← number (← take))
  return if neg then -n else n

private def duplicate (t : Token) (what : String) : Parse α :=
  parseError t "S_DUPLICATE" what

private def parseDomain (n : Token) : Parse DeclValue := do
  expect "="; let low ← signedNumber; expect ".."; let high ← signedNumber; expect ";"
  if low > high then parseError n "S_DOMAIN" "domain lower bound exceeds upper bound"
  if (low < 0 && (low < -(2^63) || high >= 2^63)) || high >= 2^64 then
    parseError n "S_UNSUPPORTED" "domain exceeds its signed or unsigned word carrier"
  return .domain low high

private def parseRecord (name : Token) : Parse DeclValue := do
  if (← peek).text == "[" then parseError (← peek) "S_UNSUPPORTED" "scalar records require monomorphic declarations"
  expect "{"
  let mut fields := #[]
  let mut names : Std.HashSet String := {}
  while !(← accept "}") do
    if (← peek).text == "pub" then parseError (← peek) "S_UNSUPPORTED" "explicit field visibility is outside this record profile"
    let field ← identifier; expect ":"; let ty ← typeRef; expect ";"
    if names.contains field.text then duplicate field s!"duplicate record field {field.text}"
    names := names.insert field.text
    fields := fields.push (field,ty)
  if fields.isEmpty then parseError name "S_UNSUPPORTED" "empty scalar records are outside this slice"
  return .record fields

private def parseSum (name : Token) : Parse DeclValue := do
  if (← peek).text == "[" then parseError (← peek) "S_UNSUPPORTED" "generic sums are outside scalar-0"
  expect "{"
  let mut variants := #[]
  let mut tags : Std.HashSet String := {}
  while (← peek).text != "}" do
    let tag ← identifier
    if tag.text == "_" then syntaxError tag "underscore is reserved for discarded pattern payloads"
    if tags.contains tag.text then duplicate tag "duplicate outcome alternative"
    tags := tags.insert tag.text
    let mut payload := #[]
    if ← accept "(" then
      if (← peek).text == ")" then syntaxError (← peek) "nullary alternatives omit parentheses in declarations"
      payload := payload.push (← typeRef)
      while ← accept "," do payload := payload.push (← typeRef)
      expect ")"
    variants := variants.push (tag,payload)
    unless ← accept "," do break
  expect "}"
  if variants.isEmpty then parseError name "S_UNSUPPORTED" "empty sums are outside scalar-0"
  return .sum variants

private def namesInParens : Parse (Array Token) := do
  expect "("
  let mut names := #[]
  unless ← accept ")" do
    names := names.push (← identifier)
    while ← accept "," do names := names.push (← identifier)
    expect ")"
  return names

private def parseEffects : Parse (Option (Array Token)) := do
  unless ← accept "!" do return none
  expect "{"
  let mut effects := #[]
  unless ← accept "}" do
    repeat
      let t ← take
      unless t.text == "spawn" do parseError t "S_EFFECT" s!"unknown effect {t.text}"
      if effects.any (fun (e : Token) => e.text == t.text) then parseError t "S_EFFECT" s!"duplicate effect {t.text}"
      effects := effects.push t
      if ← accept "}" then break
      expect ","
  if (← peek).text == "!" then parseError (← peek) "S_EFFECT" "function signature has more than one effect annotation"
  return some effects

private def parseExits : Parse (Array ExitDecl) := do
  unless ← accept "exits" do return #[]
  let mut exits := #[]
  for i in [:2] do
    if i != 0 then expect ","
    let edge ← take
    unless ["ok","err"].contains edge.text && !exits.any (fun (e : ExitDecl) => e.edge.text == edge.text) do
      parseError edge "S_SIGNATURE" "expected one ok and one err exit"
    let live ← if (← peek).text == "(" then namesInParens else pure #[]
    expect "="
    let tag ← identifier
    let payload ← if (← peek).text == "(" then namesInParens else pure #[]
    let available := Std.HashSet.ofList (live.toList.map (·.text))
    let projected := Std.HashSet.ofList (payload.toList.map (·.text))
    unless available.size == live.size && available.size == projected.size && payload.all (fun t => available.contains t.text) do
      parseError edge "S_SIGNATURE" "constructor fields must come from the live outputs of this exit"
    exits := exits.push ⟨edge,live,tag,payload⟩
  return exits

private def parseParams (isPublic : Bool) : Parse (Array ParamDecl) := do
  expect "("
  let mut params := #[]
  unless ← accept ")" do
    repeat
      let mode ← match (← peek).text with
        | "view" => do discard take; pure ParamMode.view
        | "edit" => do discard take; pure .edit
        | "take" => do discard take; pure .take
        | _ => pure .value
      let p ← identifier
      let ty ← if ← accept ":" then some <$> typeRef else pure none
      if isPublic && ty.isNone then parseError p "S_SIGNATURE" "public parameters require explicit contracts"
      params := params.push ⟨p,mode,ty⟩
      unless ← accept "," do break
    expect ")"
  return params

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
      args := args.push (← identifier)
      while ← accept "," do args := args.push (← identifier)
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
  let formals := p.frame.formals
  guard (Frame.isValueFrame p.frame formals && Identifier.valid p.name)
  let mut params := #[]
  for f in formals.dropLast do
    let (ty,mode) ← match f.type with
      | some "word" => pure ("Word",ParamMode.value)
      | some "bytes" => pure ("Bytes",ParamMode.view)
      | some "mutbytes" => pure ("Bytes",ParamMode.edit)
      | some "span" => pure ("Words",ParamMode.view)
      | _ => none
    params := params.push {name := site.token f.name, mode, type := some (.named (site.token ty))}
  let fn := {params,result := some (.named (site.token "Word")),body := .framed p d.body : FunctionDecl}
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
            let mut members := #[← identifier]
            while ← accept "," do members := members.push (← identifier)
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
