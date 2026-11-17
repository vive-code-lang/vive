-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Module
import Vive.Source.Targets

namespace Vive.Surface

/-- A package contract can declare exits/effects without an implementation. A definition
    unit can fill those declarations with `implements`. All bodies use the same grammar. -/
inductive ModuleRole where
  | source | interface | implementation
  deriving BEq

inductive ParamMode where
  | value | view | edit | take
  deriving Inhabited, Repr, BEq

def ParamMode.spelling : ParamMode → String
  | .value => "value" | .view => "view" | .edit => "edit" | .take => "take"

structure ParamDecl where
  name : Token
  mode : ParamMode := .value
  type : Option TypeRef := none
  deriving Inhabited, Repr

structure ExitDecl where
  edge : Token
  live : Array Token
  tag : Token
  payload : Array Token
  deriving Inhabited, Repr

inductive FunctionBody where
  | statements (stmts : Array Stmt)
  | framed (procedure : Source.Procedure) (lines : Array Source.Line)
  | signature
  | provider (target : Token) (args : Array Token)
  | forwarding (target : Token) (bindings : Array (Token × Expr))
  /-- Includes the declaration name and final brace. The operation grammar owns
      its role bindings and continuations, which require the checked provider. -/
  | operation (tokens : Array Token)
  deriving Inhabited, Repr

structure FunctionDecl where
  /-- Reserved numeric template header; executable admission requires instance elaboration. -/
  typeParameters : Array Token := #[]
  params : Array ParamDecl := #[]
  result : Option TypeRef := none
  effects : Option (Array Token) := none
  exits : Array ExitDecl := #[]
  body : FunctionBody := .signature
  bodySpan : Option (Token × Token) := none
  deriving Inhabited, Repr

inductive DeclValue where
  | domain (low high : Int)
  | record (fields : Array (Token × TypeRef))
  | sum (variants : Array (Token × Array TypeRef))
  | resource (finalizer : Option Token)
  | function (fn : FunctionDecl)
  | implements (params : Array Token) (body : Array Stmt)
  | projection (members : Array Token) (result : TypeRef)
  deriving Inhabited, Repr

structure Decl where
  name : Token
  isPublic : Bool
  value : DeclValue
  /-- Inclusive range from the visibility modifier or declaration keyword/name to the last
      delimiter, in the original file. Useful for authoring tools editing a complete unit. -/
  span : Token × Token := default
  /-- Ordinary definitions and `implements` both retain the braces delimiting editable code. -/
  bodySpan : Option (Token × Token) := none
  deriving Inhabited, Repr

structure ImportDecl where
  path : Token
  alias : Token
  deriving Inhabited, Repr

structure ParsedModule where
  name : Token
  imports : Array ImportDecl
  declarations : Array Decl
  statementHeads : StatementHeads := {}
  deriving Inhabited, Repr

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
    if payload.size > 3 then parseError tag "S_UNSUPPORTED" "scalar-0 admits at most three payloads per named alternative"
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
    unless !isPublic && role != .interface do
      parseError at_ "S_UNSUPPORTED" "numeric template headers require a private Source definition"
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
  unless ← accept "->" do parseError (← peek) "S_UNSUPPORTED" "an explicit return contract is required"
  let result ← typeRef
  if let some binder := typeParameters[0]? then
    for p in params do
      unless p.mode == .value && (match p.type with
        | some (.named ty) => ty.text == binder.text
        | _ => false) do
        parseError p.name "S_UNSUPPORTED" "numeric template parameters require explicit binder types and value access"
    unless (match result with | .named ty => ty.text == binder.text | _ => false) do
      parseError binder "S_UNSUPPORTED" "numeric template result must be its explicit type parameter"
    unless (← peek).text == "{" do
      parseError (← peek) "S_UNSUPPORTED" "numeric template headers require an ordinary body without effects or provider binding"
  let effectStart ← peek
  let effects ← parseEffects
  let exits ← if role == .interface then parseExits else pure #[]
  if role != .interface && effects.isSome && ["=",";"].contains (← peek).text then
    parseError effectStart "S_EFFECT" "effect annotations require an ordinary function body"
  let mut f : FunctionDecl := {typeParameters,params,result := some result,effects,exits}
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

/-- An ordinary expression can call a physical procedure when its exits
    implement the single-result calling convention of the value frontend. -/
private def framedFunction (path : String) : Parse (Token × DeclValue) := do
  let at_ ← peek
  let frame ← Frame.parseDeclaration path (some path)
  let p := frame.procedure
  let formals := p.frame.formals
  let message := "a value-module proc needs live word/view parameters and one fresh Word result; use a frame module for other exits"
  unless Frame.isValueFrame p.frame formals && Identifier.valid p.name do
    parseError at_ "S_SIGNATURE" message
  let mut params := #[]
  for f in formals.dropLast do
    unless f.live do parseError at_ "S_SIGNATURE" message
    let (ty,mode) ← match f.type with
      | some "word" => pure ("Word",ParamMode.value)
      | some "bytes" => pure ("Bytes",ParamMode.view)
      | some "mutbytes" => pure ("Bytes",ParamMode.edit)
      | some "span" => pure ("Words",ParamMode.view)
      | _ => parseError at_ "S_SIGNATURE" message
    params := params.push {name := at_.toSite.token f.name, mode, type := some (.named (at_.toSite.token ty))}
  let lowered ← liftM <| frame.lower path (some path)
  return (at_.toSite.token p.name,.function {params,result := some (.named (at_.toSite.token "Word")),body := .framed p lowered.body})

def parseModule (path source : String) (role : ModuleRole := .source) : Except String ParsedModule := do
  let parse : Parse ParsedModule := do
    expect "module"
    let name ← reference; expect ";"
    let mut imports := #[]
    while ← accept "import" do
      let path ← reference
      let alias ← if ← accept "as" then identifier else pure {path with text := (path.text.splitOn ".").getLast!}
      expect ";"; imports := imports.push ⟨path,alias⟩
    let mut declarations := #[]
    let mut seen : Std.HashSet String := {"Bool"}
    while (← peek).text != "<eof>" do
      let start := (← get).pos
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
    return {name,imports,declarations,statementHeads := (← get).statementHeads}
  let tokens ← match lex path source 1 true with
    | .ok ts => pure ts
    | .error e => do
      let ts ← lexMixed path source 1 true
      unless ts.any (·.text == "proc") do throw e
      pure ts
  return (← Pass.finish parse {path,tokens,moduleLimits := true}).1

end Vive.Surface
