-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Statements
import Vive.Surface.Frame.Family

namespace Vive.Surface.Frame.Logical

structure Parameter where
  name : String
  ty : String
  mode : String := ""
  deriving Inhabited

abbrev Signatures := Std.HashMap String (Array Token)

structure Header where
  declaration : Source.Declaration
  outputs : List Parameter
  failure : List String
  inputs : List Parameter
  expression : Array Token
  deriving Inhabited

private def symbol : Parse String := do
  let t ← Surface.take
  unless Identifier.valid t.text (allowHyphen := true) do Surface.syntaxError t "expected a place name"
  return t.text

private def parameters (stop : List String) (withMode : Bool) (defaults : PlaceTypes) : Parse (List Parameter) := do
  let mut fields := #[]
  while !stop.contains (← Surface.peek).text do
    let mode ← if withMode && (← Surface.accept "?") then pure "out"
      else if withMode && Identifier.valid (← Surface.peekAt 1).text && ["edit","take","val"].contains (← Surface.peek).text then
        pure (← Surface.take).text else pure ""
    let mut names := #[← symbol]
    while !(":" :: "," :: stop).contains (← Surface.peek).text do names := names.push (← symbol)
    let ty ← if ← Surface.accept ":" then some <$> parseWord ("," :: stop) else pure none
    for n in names do
      let some type := ty <|> defaults.lookup n | Surface.syntaxError (← Surface.peek) s!"missing type for '{n}'"
      fields := fields.push ⟨n,type,mode⟩
    unless ← Surface.accept "," do break
  return fields.toList

def placeTypes (path : String) (line : Nat) (text : String) (known : PlaceTypes) : Except String PlaceTypes := do
  let read : Parse PlaceTypes := do
    Surface.expect "places"
    if ← Surface.accept ":" then
      let ty ← parseWord ["<eof>"]
      return {known with defaultType := some ty}
    let xs ← parameters ["<eof>"] false {}
    let mut types := known.named
    for x in xs do
      if types.contains x.name then Surface.syntaxError (← Surface.peek) s!"duplicate place type for '{x.name}'"
      types := types.insert x.name x.ty
    return {known with named := types}
  return (← Pass.finish read {path,tokens := ← lexFrame path text line}).1

/-- A named frame carries its branded places together. Each omitted exit
    preserves the input state. Core expands states in the defining module. -/
private def frameStates : Parse (List String) := do
  let mut groups := #[]
  repeat
    Surface.expect "%"
    let name ← symbol
    let state ← if ← Surface.accept "." then pure ("." ++ (← symbol)) else pure ""
    groups := groups.push ("%" ++ name ++ state)
    unless ← Surface.accept "," do break
  return groups.toList

/-- Direct signatures put default-typed parameters next to their modes.
    A new mode or the end of a type annotation starts the next parameter group.
    Commas can end a group explicitly. Normalize once so both source forms use
    the same place, ownership and ABI elaboration. -/
private def signaturePlaces (tokens : Array Token) : Array Token := Id.run do
  let name := if ["private","policy"].contains tokens[0]!.text then 2 else 1
  let mut i := name+1
  if tokens[i]?.any (·.text == "<") then
    let mut nesting := 0
    while i+1 < tokens.size do
      let t := tokens[i]!.text
      if t == "<" then nesting := nesting+1
      if t == ">" then nesting := nesting-1
      if t == ">>" then nesting := nesting-2
      i := i+1
      if nesting == 0 then break
  if tokens[i]?.any (·.text == "cold") then i := i+1
  if tokens[i]?.any (fun t => ["(",":","<eof>"].contains t.text) then return tokens
  let mut out := (tokens.extract 0 i).push (tokens[i]!.toSite.token "(")
  let mut names := false
  let mut annotation := false
  let mut nest := 0
  while i+1 < tokens.size do
    let t := tokens[i]!
    if nest == 0 && ["->","!","="].contains t.text then break
    let prior := tokens[i-1]!
    let spaced := t.column > prior.column + prior.text.length
    let marker := ["edit","val","take","?"].contains t.text
    if names && nest == 0 && spaced && prior.text != ":" &&
        (marker || (annotation && Identifier.valid t.text)) then
      out := out.push (t.toSite.token ",")
      annotation := false
      names := false
    out := out.push t
    if t.text == "<" then nest := nest+1
    if t.text == ">" then nest := nest-1
    if t.text == ">>" then nest := nest-2
    if nest == 0 then
      if t.text == ":" then annotation := true
      else if t.text == "," then
        annotation := false
        names := false
      else if !annotation && (names || !marker ||
          (prior.text == "edit" || prior.text == "take" || prior.text == "val" || prior.text == "?")) then
        names := true
    i := i+1
  return (out.push (tokens[i]!.toSite.token ")")) ++ tokens.extract i tokens.size

private def parseHeader (file : Option String) (defaults : PlaceTypes) : Parse Header := do
  let site ← Surface.peek
  let vis ← if ← Surface.accept "private" then pure ["private"]
    else if ← Surface.accept "policy" then pure ["policy"] else pure []
  Surface.expect "fn"
  let (n,cold) ← procedureName
  let prefixWords := vis ++ ["proc",n] ++ (if cold then ["cold"] else [])
  Surface.expect "("
  if (← Surface.peek).text == "%" then
    let entry ← frameStates
    Surface.expect ")"
    let ok ← if ← Surface.accept "->" then frameStates else pure ["="]
    let err ← if ← Surface.accept "!" then frameStates else pure ["="]
    Surface.expect "<eof>"
    let words := ["in"] ++ entry ++ ["ok"] ++ ok ++ ["err"] ++ err
    let frame ← liftM <| Source.Signature.parse words
    let header : Source.Line := ⟨site.line,prefixWords ++ words,file,site.column⟩
    return ⟨{header,procedure := some ⟨n,frame,cold⟩},[],[],[],#[]⟩
  let declared ← parameters [")"] true defaults
  Surface.expect ")"
  let inputs := declared.filter (·.mode != "out")
  let explicit := declared.filter (·.mode == "out")
  let byName := Std.HashMap.ofList (declared.map fun p => (p.name,p))
  let types := { defaults with named := declared.foldl (fun env p => env.insert p.name p.ty) defaults.named }
  let outputs ← if ← Surface.accept "->" then parameters ["!","=","<eof>"] false types else pure []
  let mut failure := #[]
  let mut errorOutputs := #[]
  if ← Surface.accept "!" then
    repeat
      let field ← symbol
      failure := failure.push field
      if ← Surface.accept ":" then
        errorOutputs := errorOutputs.push ⟨field,← parseWord [",","=","<eof>"],""⟩
      else if !byName.contains field && !outputs.any (·.name == field) then
        if let some ty := defaults.lookup field then errorOutputs := errorOutputs.push ⟨field,ty,""⟩
      discard <| Surface.accept ","
      if ["=","<eof>"].contains (← Surface.peek).text then break
  let returned := inputs.filter (·.mode == "take")
  for result in outputs do
    if let some input := byName[result.name]? then
      unless ["out","take"].contains input.mode && result.ty == input.ty do
        Surface.syntaxError site s!"success result '{result.name}' must match a result place or a taken input"
  let rest := (outputs ++ errorOutputs.toList).filter fun p => !byName.contains p.name
  for p in errorOutputs do
    if byName[p.name]?.any (·.ty != p.ty) then
      Surface.syntaxError site s!"conflicting failure type for '{p.name}'"
  unless Vive.allDistinct ((declared ++ rest).map (·.name)) do Surface.syntaxError site "duplicate parameter or output"
  unless Vive.allDistinct (outputs.map (·.name)) do Surface.syntaxError site "duplicate success output"
  unless Vive.allDistinct failure.toList do Surface.syntaxError site "duplicate failure place"
  let retained := inputs.filter (·.mode != "take") |>.map (·.name)
  let allowed := (returned ++ explicit ++ rest).map (·.name)
  for f in failure do
    unless allowed.contains f do Surface.syntaxError site s!"unknown or already retained failure place '{f}'"
  let formals := declared.flatMap fun p =>
    (if p.mode == "val" then ["val"] else []) ++
    [p.name ++ (if p.mode == "out" then "?:" else ":") ++ p.ty]
  let args := formals ++ rest.map (fun p => p.name ++ "?:" ++ p.ty)
  let clause := fun (xs : List String) => if xs.isEmpty then ["-"] else xs
  let exit := fun (xs : List String) =>
    if retained.length == inputs.length then "=" :: xs else clause (retained ++ xs)
  let words := ["in"] ++ clause args ++ ["ok"] ++ exit (outputs.map (·.name)) ++
    ["err"] ++ exit failure.toList
  let frame ← liftM <| Source.Signature.parse words
  let ordinary := (inputs.filter (·.mode.isEmpty)).map (·.name)
  let requiredReadOnly := frame.formals.zipIdx.filterMap fun (f,i) =>
    if ordinary.contains f.name then some i else none
  let frame := {frame with requiredReadOnly}
  let header : Source.Line := ⟨site.line,prefixWords ++ words,file,site.column⟩
  let tail ← if ← Surface.accept "=" then do
    let c ← get
    pure (c.tokens.extract c.pos (c.tokens.size-1))
    else do Surface.expect "<eof>"; pure #[]
  return {declaration := {header, procedure := some ⟨n,frame,cold⟩}, inputs,outputs,
          failure := failure.toList, expression := tail}

def signature (path : String) (line : Nat) (text : String) (defaults : PlaceTypes) : Except String (String × Array Token) := do
  let ts ← lexFrame path text line
  let name := ts[1]!
  unless Surface.validName name.text do
    failAt path name.toSite "S_SIGNATURE" "expected a named procedure signature"
  let signature := ts.extract 2 (ts.size-1)
  if signature.any (·.text == "=") then failAt path name.toSite "S_SIGNATURE" "signature cannot have a body"
  let tokens := signaturePlaces (#[name.toSite.token "fn",name] ++ signature ++ #[ts.back!])
  discard <| Pass.finish (parseHeader none defaults) {path,tokens}
  return (name.text,tokens.extract 2 (tokens.size-1))

def header (path : String) (file : Option String) (line : Nat) (text : String)
    (signatures : Signatures := {}) (defaults : PlaceTypes := {}) (qualifier := "") : Except String Header := do
  let mut tokens ← lexFrame path text line
  let mut provider := none
  let exported := tokens[0]!.text == "pub"
  if exported then tokens := tokens.extract 1 tokens.size
  let visibility := if exported then [] else ["private"]
  if tokens[0]!.text == "extern" then
    let site := tokens[0]!
    unless tokens[1]!.text == "c" do failAt path site.toSite "S_SIGNATURE" "expected extern c"
    let binding := tokens.size-3
    unless tokens[binding]!.text == "=" && Identifier.valid tokens[binding+1]!.text do
      failAt path site.toSite "S_SIGNATURE" "expected = followed by a C symbol"
    let mode := if Identifier.valid tokens[3]!.text then tokens[2]!.text else ""
    let (start, contract) := match mode with
      | "noescape" => (3, ["nounwind", mode])
      | "threadsafe" | "transfer" => (3, [mode, "nounwind"])
      | _ => (2, ["nounwind"])
    provider := some (contract, tokens[binding+1]!.text)
    tokens := #[site.toSite.token "fn"] ++
      tokens.extract start binding ++ #[tokens.back!]
  let i := if ["private","policy"].contains tokens[0]!.text then 3 else 2
  if tokens[i]?.any (·.text == ":") then
    let site := tokens[i+1]!
    let some sig := signatures[site.text]? | failAt path site.toSite "S_SIGNATURE" s!"unknown signature '{site.text}'"
    tokens := tokens.extract 0 i ++ sig ++ tokens.extract (i+2) tokens.size
  unless qualifier.isEmpty do
    let name := tokens[i-1]!
    tokens := tokens.set! (i-1) {name with text := qualifier ++ name.text}
  let h := (← Pass.finish (parseHeader file defaults) {path,tokens := signaturePlaces tokens}).1
  let some (contract, externalName) := provider | return h
  let proc := h.declaration.procedure.get!
  if proc.cold || !h.expression.isEmpty then
    failAt path tokens[0]!.toSite "S_SIGNATURE" "foreign procedures take a signature and a C symbol"
  let words := visibility ++ ["foreign","trusted"] ++ contract ++ ["proc",proc.name,"c",externalName] ++
    h.declaration.header.words.drop 2
  return {h with declaration := {h.declaration with header := {h.declaration.header with words}}}

/-- Skip delimiters belonging to conditionals nested inside this statement. -/
private def statementBoundary (tokens : Array Token) (words : List String) : Option Nat := Id.run do
  let mut pending := 0
  for i in [1:tokens.size] do
    let word := tokens[i]!.text
    if word == "if" then pending := pending+1
    else if word == "else" && pending != 0 then pending := pending-1
    else if pending == 0 && words.contains word then return some i
  return none

/-- A value-producing arm has the same evaluation and publication rules as
    the corresponding statement in that branch. Tuple destinations are bound
    by the enclosing layout and assigned only in the selected arm. -/
private def conditionalArms (path : String) (tokens assign : Array Token) : Except String (Array Token) := do
  let t := tokens[0]!
  let some yes := statementBoundary tokens ["then"] | failAt path t.toSite "S_SYNTAX" "expected then"
  let some no := statementBoundary tokens ["else"] | failAt path t.toSite "S_SYNTAX" "expected else"
  unless yes < no && no+1 < tokens.size do failAt path t.toSite "S_SYNTAX" "expected two conditional values"
  let arm := fun (a : Array Token) =>
    let a := if assign.any (·.text == ",") && a[0]?.any (·.text == "(") && a.back?.any (·.text == ")")
      then a.extract 1 (a.size-1) else a
    #[t.toSite.token "{"] ++ assign ++ a ++ #[t.toSite.token ";",t.toSite.token "}"]
  return tokens.extract 0 yes ++ arm (tokens.extract (yes+1) no) ++ #[t.toSite.token "else"] ++ arm (tokens.extract (no+1) tokens.size)

/-- Select statically known branches and instantiate literal rows before
    allocating locals or lowering runtime control flow. -/
private partial def expandStatic (path : String) (tokens : Array Token) : Except String (Array Token) := do
  unless tokens.any (·.text == "static") do return tokens
  let mut result := #[]
  let mut active : List (Nat × Nat) := []
  let mut i := 0
  while i < tokens.size-1 do
    let head := tokens[i]!
    if i == 0 || tokens[i-1]!.line != head.line then
      active := active.dropWhile fun (column,_) => head.column <= column
    let removed := (active.head?.map Prod.snd).getD 0
    if head.text != "static" || !["for","if"].contains tokens[i+1]!.text then
      result := result.push {head with column := head.column-removed}; i := i+1; continue
    let conditional := tokens[i+1]!.text == "if"
    let (family,first,enabled) ← if conditional then do
      let negated := tokens[i+2]!.text == "!"
      let at_ := i + (if negated then 3 else 2)
      let t := tokens[at_]!
      let value ← match t.text with
        | "true" => pure true | "false" => pure false
        | _ => failAt path t.toSite "S_SYNTAX" "static if expects true or false"
      pure (⟨#[],#[]⟩,at_+1,value != negated)
    else do
      let (f,c) ← Pass.finish familyHeader {path,tokens,pos := i}
      pure (f,c.pos,true)
    if first >= tokens.size-1 || tokens[first]!.column <= head.column || tokens[first]!.line == tokens[first-1]!.line then
      failAt path head.toSite "S_SYNTAX" "expected an indented static body"
    let shift := tokens[first]!.column - head.column
    let mut stop := first
    while stop < tokens.size-1 do
      if (stop == first || tokens[stop-1]!.line != tokens[stop]!.line) && tokens[stop]!.column <= head.column then break
      stop := stop+1
    if conditional then
      if enabled then
        active := (head.column,removed+shift) :: active
        i := first
      else i := stop
      continue
    for row in family.rows do
      let bindings := Std.HashMap.ofList (family.names.toList.zip row.toList)
      -- A synthetic block scopes each copy, including single-line template bodies.
      result := result.push ({head with column := head.column-removed}.toSite.token "{")
      let rowTokens := (tokens.extract first stop).map fun t =>
        {t with text := bindings.getD t.text t.text, column := t.column-shift-removed}
      let body ← expandStatic path (rowTokens.push tokens.back!)
      result := result ++ body.pop
      result := result.push ({head with column := head.column-removed}.toSite.token "}")
    i := stop
  return result.push tokens.back!

/-- Statement operands can be separated by whitespace when each is a single
    place, literal, or forwarded range. Keep selectors, windows and generic
    arguments attached to their root. The normal call binder owns the modes,
    fresh results and failure continuation in either spelling. -/
private def placeCalls (tokens : Array Token) : Array Token := Id.run do
  let mut result := #[]
  let mut copied := 0
  let mut i := 0
  while i+1 < tokens.size do
    let first := tokens[i]!
    let start := i
    i := i+1
    while i+1 < tokens.size && tokens[i]!.line == first.line do i := i+1
    let head := if first.text == "invoke" then start+1 else start
    if head >= i || !Identifier.valid tokens[head]!.text then continue
    if head == start && ["let","if","else","while","for","with","guard","on","return","fail",
        "goto","static","expand","read","write","drop","clear","match","case","retry","repeat","until",
        "break","continue","yield","unpack!","split","parallel"].contains first.text then continue
    let adjacent := fun (a b : Token) => b.column == a.column + a.text.length
    let mut j := head+1
    while j < i && adjacent tokens[j-1]! tokens[j]! && tokens[j]!.text != "(" do j := j+1
    if j >= i then continue
    let arg := tokens[j]!.text
    if (!Identifier.valid arg && !arg.front.isDigit && arg != ".." && !arg.startsWith "\"") ||
        ["in","then","else","or","either"].contains arg then continue
    -- Mixed expression statements and ordinary type/field declarations have
    -- punctuation between top-level values. Leave those to their own parser.
    let firstArg := j
    let mut out := #[]
    let mut valid := true
    while j < i do
      let t := tokens[j]!
      if ["?","else","->","either","or"].contains t.text then break
      if !Identifier.valid t.text && !t.text.front.isDigit && t.text != ".." &&
          !t.text.startsWith "\"" then valid := false; break
      if !out.isEmpty then out := out.push (t.toSite.token ",")
      out := out.push t
      j := j+1
      while j < i && adjacent tokens[j-1]! tokens[j]! &&
          !["?","->",";","{","}"].contains tokens[j]!.text do
        out := out.push tokens[j]!
        j := j+1
    if !valid || (j < i && !["?","else","->","either","or"].contains tokens[j]!.text) then continue
    result := result ++ tokens.extract copied firstArg
    result := (result.push (tokens[firstArg]!.toSite.token "(")) ++ out
    result := result.push (tokens[j-1]!.toSite.token ")")
    copied := j
  return if copied == 0 then tokens else result ++ tokens.extract copied tokens.size

private def operators (tokens : Array Token) : Array Token := Id.run do
  let mut out := #[]
  let mut i := 0
  while i < tokens.size do
    let t := tokens[i]!
    let next := tokens[i+1]?
    if ["<<",">>"].contains t.text && next.any (fun u => u.text == "%" && u.line == t.line && u.column == t.column+2) then
      out := out.push {t with text := t.text ++ "%"}
      i := i+2
    else
      out := out.push t
      i := i+1
  return out

private def transfers := ["return","fail","goto","break","continue"]

private def layout (path : String) (input : Array Token) : Except String (Array Token) := do
  let tokens := operators input
  let mut result := #[tokens[0]!.toSite.token "{"]
  let mut levels := [tokens[0]!.column]
  let mut i := 0
  while i < tokens.size - 1 do
    let first := tokens[i]!
    while !levels.tail!.isEmpty && levels.head! > first.column do
      result := result.push (first.toSite.token "}")
      levels := levels.tail!
    unless levels.head! == first.column do
      return ← failAt path first.toSite "S_SYNTAX"
        s!"inconsistent indentation, align this statement at column {levels.head!}"
    if first.text == "{" || first.text == "}" then
      result := result.push first
      i := i+1
      continue
    let start := i
    while i < tokens.size - 1 && tokens[i]!.line == first.line do i := i+1
    let line := tokens.extract start i
    let arm := if line[1]?.any (·.text == "=>") then some 1
      else if line[1]?.any (·.text == "|") then line.findIdx? (·.text == "=>") else none
    let assigned := line[1]?.any (fun t => ["=",":="].contains t.text) || line[2]?.any (·.text == "=")
    let indented := i < tokens.size - 1 && tokens[i]!.column > first.column
    let pending := (!assigned && ["if","else","while","for","with","match","retry","repeat"].contains first.text && !(first.text == "match" && line[1]?.any (·.text == "(")) && line.back!.text != ":") || arm == some (line.size-1) ||
      (first.text == "on" && line.size == 2 && line.back!.text == "fail")
    if let some recovery := line.findIdx? (·.text == "or") then
      if line[recovery+1]?.any (·.text == "return") && !pending then
        let site := line[recovery]!.toSite
        result := result ++ #[site.token "{",site.token "on",site.token "fail"] ++ line.extract (recovery+1) line.size ++
          #[site.token ";"] ++ line.extract 0 recovery ++ #[site.token ";",site.token "}"]
        continue
    if let some eq := line.findIdx? (·.text == "=") then
      if line[eq+1]?.any (·.text == "if") &&
          (eq == 1 || line[1]?.any (·.text == ",") || line[1]?.any (·.text == ".")) then
        result := result ++ (← conditionalArms path (line.extract (eq+1) line.size) (line.extract 0 (eq+1)))
        continue
    if pending && first.text == "if" then
      -- With an indented body a transfer name may occur as a place in the condition.
      let exits := if indented then ["return","fail"] else transfers
      if let some at_ := statementBoundary line ("then" :: exits) then
        if line[at_]!.text == "then" then result := result ++ (← conditionalArms path line #[first.toSite.token "return"])
        else
          result := result ++ line.extract 0 at_ ++ #[first.toSite.token "{"] ++ line.extract at_ line.size ++
            #[first.toSite.token ";",first.toSite.token "}"]
        continue
    if let some arrow := arm then
      -- A constant return needs no shared computation. Keeping that exit at
      -- each byte match lets the extent dispatch specialize its own bucket.
      if first.text.startsWith "\"" && arrow > 1 && line.size == arrow+2 && line.back!.text.front.isDigit then
        let alternatives := line.extract 0 arrow
        if alternatives.size % 2 == 1 && alternatives.toList.zipIdx.all (fun (key,i) =>
            if i % 2 == 0 then key.text.startsWith "\"" else key.text == "|") then
          for key in alternatives do
            if key.text == "|" then continue
            result := result ++ #[key.toSite.token "case",key,line[arrow]!,key.toSite.token "{",
              key.toSite.token "return",line.back!,key.toSite.token ";",key.toSite.token "}"]
          continue
      result := result.push (first.toSite.token "case") ++ line.extract 0 (arrow+1)
      if !pending then
        let body := line.extract (arrow+1) line.size
        let value := !transfers.contains body[0]!.text && !body[1]?.any (·.text == "=")
        result := result.push (first.toSite.token "{")
        if body[0]!.text == "if" then
          result := result ++ (← conditionalArms path body #[first.toSite.token "return"])
        else
          if value then result := result.push (body[0]!.toSite.token "return")
          result := result ++ body
          result := result.push (line.back!.toSite.token ";")
        result := result.push (line.back!.toSite.token "}")
        continue
    else if line.size ≥ 3 && line[2]!.text == "=" &&
        ["+","-","*","/","%","+%","-%","*%","&","|","^","<<",">>","<<%",">>%"].contains line[1]!.text then
      result := result ++ #[first,line[2]!,first,line[1]!,first.toSite.token "("] ++ line.extract 3 line.size
      result := result.push (line.back!.toSite.token ")")
    else result := result ++ line
    if pending then
      unless indented do
        return ← failAt path first.toSite "S_SYNTAX"
          s!"expected an indented block after '{first.text}', start its body beyond column {first.column}"
      levels := tokens[i]!.column :: levels
      result := result.push (first.toSite.token "{")
    else if line.back!.text != ":" then result := result.push (first.toSite.token ";")
  let last := tokens.back!
  for _ in levels.drop 1 do result := result.push (last.toSite.token "}")
  return (result.push (last.toSite.token "}")).push last

/-- A comma on the right outside an operand or a call makes this a tuple
    of word expressions. A single call supplies its own result types. -/
private def scalarTuple (line : Array Token) (names : Std.HashSet String) : Bool := Id.run do
  let some eq := line.findIdx? (·.text == "=") | return false
  if line[eq+1]?.any (·.text == "if") then return true
  let tokens := (line.extract (eq+1) line.size).push (line.back!.toSite.token "<eof>")
  let .ok (_,rest) := Pass.finish Surface.expression
    {path := "", tokens, logicalFrame := true, moduleLimits := false, placeNames := names} | return false
  return tokens[rest.pos]?.any (·.text == ",")

/-- Bind procedure-local scalar destinations before lowering control flow.
    A definition in either arm names the same frame place. Core checks that
    every incoming edge initializes the place before a use. Explicit lets
    still introduce lexical bindings and allow shadowing. -/
private def inferredWords (tokens : Array Token) (inputs outputs : List Parameter) : Array Token := Id.run do
  let mut known := Std.HashSet.ofList ((inputs ++ outputs).map (·.name))
  let mut words := #[]
  let mut i := 0
  while i < tokens.size-1 do
    let start := i
    let t := tokens[i]!
    while i < tokens.size-1 && tokens[i]!.line == t.line do i := i+1
    let atLine := fun (k : Nat) => if start+k < i then tokens[start+k]? else none
    let resultCount := match t.text with
      | "set" | "shl" | "shr" | "clz" | "ctz" | "sext" | "sar" | "mulhi" => 1
      | "divmod" => 2
      | "select" => if tokens[start+1]?.any (·.text == ".") then 1 else 0
      | "bytes" | "span" | "slots" | "buffer" | "slice" | "owner" =>
        if tokens[start+2]?.any (fun u => ["len","capacity"].contains u.text ||
            (["bytes","span"].contains t.text && ["load","read"].contains u.text)) then 1 else 0
      | _ => 0
    if resultCount != 0 then
      let arg := if tokens[start+1]?.any (·.text == ".") then start+4 else start+2
      if tokens[arg-1]?.any (·.text == "(") then
        for j in [:resultCount] do
          if let some n := tokens[arg+j*2]? then
            if Identifier.valid n.text && !known.contains n.text then
              known := known.insert n.text
              words := words.push n
    if t.text == "read" && (atLine 2).any (·.text == "[") then
      let mut depth := 1
      let mut j := start+3
      while j < i && depth != 0 do
        if tokens[j]!.text == "[" then depth := depth+1
        if tokens[j]!.text == "]" then depth := depth-1
        j := j+1
      while j < i do
        let n := tokens[j]!.text
        if ["(",","].contains tokens[j-1]!.text && Identifier.valid n && !known.contains n then
          known := known.insert n
          words := words.push tokens[j]!
        j := j+1
    if t.text == "let" then
      let mut inNames := true
      let mut angles := 0
      for j in [start+1:i] do
        let w := tokens[j]!.text
        if w == "<" then angles := angles+1
        else if w == ">" then angles := angles-1
        else if w == ">>" then angles := angles-2
        else if w == "," && angles == 0 then inNames := true
        else if w == ":" || w == "=" then inNames := false
        else if inNames && Identifier.valid w then known := known.insert w
    else if t.text == "with" then
      if tokens[start+3]?.any (·.text == "as") then
        for j in [start+4:i] do known := known.insert tokens[j]!.text
    else if tokens[start+1]?.any (·.text == ",") && scalarTuple (tokens.extract start i) known then
      for j in [start:i] do
        let n := tokens[j]!.text
        if n == "=" then break
        if n != "," && Identifier.valid n && !known.contains n then
          known := known.insert n
          words := words.push tokens[j]!
    else if (atLine 1).any (·.text == "=") && (atLine 3).any (·.text == "=") then
      let mut targets := #[]
      let mut j := start
      while j+1 < i && Identifier.valid tokens[j]!.text && tokens[j+1]!.text == "=" do
        targets := targets.push tokens[j]!
        j := j+2
      for n in targets.reverse do
        unless known.contains n.text do
          known := known.insert n.text
          words := words.push n
    else if t.text == "for" then known := known.insert tokens[start+1]!.text
    else if t.text == "static" then known := known.insert tokens[start+2]!.text
    else if Identifier.valid t.text && !known.contains t.text && !(atLine 2).any (·.text == "&") &&
        ((atLine 1).any (·.text == "=") ||
         ((atLine 1).any (fun op => ["+","-","*","/","%","&","|","^","<<",">>","+%","-%","*%","<<%",">>%"].contains op.text) &&
          ((atLine 2).any (·.text == "=") || ((atLine 2).any (·.text == "%") && (atLine 3).any (·.text == "="))))) then
      known := known.insert t.text
      words := words.push t
  return words

def lower (path : String) (file : Option String) (h : Header) (source : String)
    (firstLine : Nat) (shapes : RecordShapes) (calls : Callables)
    (framePlaces : Std.HashMap String (List Source.Formal) := {}) (defaults : PlaceTypes := {})
    (arithmetic : WordArithmetic := .checked) (tables : Tables := {}) (qualifier := "") : Except String Source.Declaration := do
  let procedure := h.declaration.procedure.get!
  let sig := procedure.frame
  let tokens ← if h.expression.isEmpty then lexFrame path source firstLine else do
    let s := h.expression[0]!.toSite
    pure ((if h.expression[0]!.text == "if" then h.expression
      else if h.outputs.isEmpty then h.expression
      else #[s.token "return"] ++ h.expression).push (s.token "<eof>"))
  let claimed := h.inputs.filter (·.mode == "take")
  let cleanup := fun (fields : List String) =>
    claimed.filter (fun p => ["word","bool"].contains p.ty && !fields.contains p.name) |>.map (·.name)
  let floatParam ← if procedure.name.contains ':' then do
    let d ← Core.declaredProc procedure.name
    pure (if d.floatFamily then d.params.head? else none)
    else pure none
  let logical : LogicalExits := {
    floatParam, qualifier
    arithmetic, success := h.outputs.map (·.name), failure := h.failure
    clearSuccess := cleanup (h.outputs.map (·.name)), clearFailure := cleanup h.failure
    readOnly := (h.inputs.filter fun p => p.mode.isEmpty && ["word","bool"].contains p.ty).map (·.name)
  }
  let tokens ← expandStatic path (placeCalls tokens)
  let groupFormals := sig.entry.flatMap fun field => match field with
    | .group marker => framePlaces.getD ((marker.drop 1).splitOn ".").head! []
    | _ => []
  let places := h.inputs ++ groupFormals.map (fun f => ⟨f.name,f.type.getD "", ""⟩)
  let inferred := inferredWords tokens places (sig.formals.filter (!·.live) |>.map fun f => ⟨f.name,f.type.getD "word",""⟩)
  let body ← Frame.lower path file sig (← layout path tokens) (some logical) shapes calls inferred groupFormals defaults tables
  return {h.declaration with body}

end Vive.Surface.Frame.Logical
