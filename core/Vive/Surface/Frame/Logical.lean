-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Statements

namespace Vive.Surface.Frame.Logical

structure Parameter where
  name : String
  ty : String
  mode : String := ""
  deriving Inhabited

abbrev PlaceTypes := Std.HashMap String String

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
    let mode ← if withMode && (← Surface.peekAt 1).text != ":" && ["edit","take","val"].contains (← Surface.peek).text then
        pure (← Surface.take).text else pure ""
    let mut names := #[← symbol]
    while !(":" :: "," :: stop).contains (← Surface.peek).text do names := names.push (← symbol)
    let ty ← if ← Surface.accept ":" then some <$> parseWord ("," :: stop) else pure none
    for n in names do
      let some type := ty <|> defaults[n]? | Surface.syntaxError (← Surface.peek) s!"missing type for '{n}'"
      fields := fields.push ⟨n,type,mode⟩
    unless ← Surface.accept "," do break
  return fields.toList

def placeTypes (path : String) (line : Nat) (text : String) (known : PlaceTypes) : Except String PlaceTypes := do
  let read : Parse PlaceTypes := do
    Surface.expect "places"
    let xs ← parameters ["<eof>"] false {}
    let mut types := known
    for x in xs do
      if types.contains x.name then Surface.syntaxError (← Surface.peek) s!"duplicate place type for '{x.name}'"
      types := types.insert x.name x.ty
    return types
  return (← Pass.finish read {path,tokens := ← lexFrame path text line}).1

private def parseHeader (file : Option String) (defaults : PlaceTypes) : Parse Header := do
  let site ← Surface.peek
  let vis ← if ← Surface.accept "private" then pure ["private"]
    else if ← Surface.accept "policy" then pure ["policy"] else pure []
  Surface.expect "fn"
  let n ← parseWord ["("]
  Surface.expect "("
  let inputs ← parameters [")"] true defaults
  Surface.expect ")"
  let outputs ← if ← Surface.accept "->" then parameters ["!","=","<eof>"] false defaults else pure []
  let mut failure := #[]
  let mut errorOutputs := #[]
  if ← Surface.accept "!" then
    repeat
      let field ← symbol
      failure := failure.push field
      if ← Surface.accept ":" then
        errorOutputs := errorOutputs.push ⟨field,← parseWord [",","=","<eof>"],""⟩
      discard <| Surface.accept ","
      if ["=","<eof>"].contains (← Surface.peek).text then break
  let all := inputs ++ outputs ++ errorOutputs.toList
  unless Vive.allDistinct (all.map (·.name)) do Surface.syntaxError site "duplicate parameter or output"
  unless Vive.allDistinct failure.toList do Surface.syntaxError site "duplicate failure place"
  let retained := inputs.filter (·.mode != "take") |>.map (·.name)
  let allowed := (inputs.filter (·.mode == "take") ++ outputs ++ errorOutputs.toList).map (·.name)
  for f in failure do
    unless allowed.contains f do Surface.syntaxError site s!"unknown or already retained failure place '{f}'"
  let formals := inputs.flatMap fun p =>
    (if p.mode == "val" then ["val"] else []) ++ [p.name ++ ":" ++ p.ty]
  let args := formals ++ (outputs ++ errorOutputs.toList).map (fun p => p.name ++ "?:" ++ p.ty)
  let clause := fun (xs : List String) => if xs.isEmpty then ["-"] else xs
  let exit := fun (xs : List String) =>
    if retained.length == inputs.length then "=" :: xs else clause (retained ++ xs)
  let words := ["in"] ++ clause args ++ ["ok"] ++ exit (outputs.map (·.name)) ++
    ["err"] ++ exit failure.toList
  let frame ← liftM <| Source.Signature.parse words
  let header : Source.Line := ⟨site.line,vis ++ ["proc",n] ++ words,file,site.column⟩
  let tail ← if ← Surface.accept "=" then do
    let c ← get
    pure (c.tokens.extract c.pos (c.tokens.size-1))
    else do Surface.expect "<eof>"; pure #[]
  return {declaration := {header, procedure := some ⟨n,frame,false⟩}, inputs,outputs,
          failure := failure.toList, expression := tail}

def signature (path : String) (line : Nat) (text : String) (defaults : PlaceTypes) : Except String (String × Array Token) := do
  let ts ← lexFrame path text line
  let name := ts[1]!
  unless Surface.validName name.text && ts[2]!.text == "(" do
    failAt path name.toSite "S_SIGNATURE" "expected a named procedure signature"
  let signature := ts.extract 2 (ts.size-1)
  if signature.any (·.text == "=") then failAt path name.toSite "S_SIGNATURE" "signature cannot have a body"
  let tokens := #[name.toSite.token "fn",name] ++ signature ++ #[ts.back!]
  discard <| Pass.finish (parseHeader none defaults) {path,tokens}
  return (name.text,signature)

def header (path : String) (file : Option String) (line : Nat) (text : String)
    (signatures : Signatures := {}) (defaults : PlaceTypes := {}) : Except String Header := do
  let mut tokens ← lexFrame path text line
  let i := if ["private","policy"].contains tokens[0]!.text then 3 else 2
  if tokens[i]?.any (·.text == ":") then
    let site := tokens[i+1]!
    let some sig := signatures[site.text]? | failAt path site.toSite "S_SIGNATURE" s!"unknown signature '{site.text}'"
    tokens := tokens.extract 0 i ++ sig ++ tokens.extract (i+2) tokens.size
  return (← Pass.finish (parseHeader file defaults) {path,tokens}).1

/-- A value-producing arm has the same evaluation and publication rules as
    the corresponding statement in that branch. Tuple destinations are bound
    by the enclosing layout and assigned only in the selected arm. -/
private def conditionalArms (path : String) (tokens assign : Array Token) : Except String (Array Token) := do
  let t := tokens[0]!
  let some yes := tokens.findIdx? (·.text == "then") | failAt path t.toSite "S_SYNTAX" "expected then"
  let some no := tokens.findIdx? (·.text == "else") | failAt path t.toSite "S_SYNTAX" "expected else"
  unless yes < no && no+1 < tokens.size do failAt path t.toSite "S_SYNTAX" "expected two conditional values"
  let arm := fun (a : Array Token) =>
    let a := if assign.any (·.text == ",") && a[0]?.any (·.text == "(") && a.back?.any (·.text == ")")
      then a.extract 1 (a.size-1) else a
    #[t.toSite.token "{"] ++ assign ++ a ++ #[t.toSite.token ";",t.toSite.token "}"]
  return tokens.extract 0 yes ++ arm (tokens.extract (yes+1) no) ++ #[t.toSite.token "else"] ++ arm (tokens.extract (no+1) tokens.size)

/-- Translate indentation to the same block tokens consumed by the physical
    frontend. Synthesized punctuation retains the authored statement site. -/
private def expandStatic (path : String) (tokens : Array Token) : Except String (Array Token) := do
  let mut result := #[]
  let mut i := 0
  while i < tokens.size-1 do
    let head := tokens[i]!
    if head.text != "static" || tokens[i+1]!.text != "for" then
      result := result.push head; i := i+1; continue
    if i+5 >= tokens.size then failAt path head.toSite "S_SYNTAX" "incomplete static iteration"
    let binder := tokens[i+2]!
    if tokens[i+3]!.text != "in" || tokens[i+4]!.text != "[" then
      failAt path head.toSite "S_SYNTAX" "expected static for name in [literal, ...]"
    let mut at_ := i+5
    let mut values := #[]
    while tokens[at_]!.text != "]" do
      let t := tokens[at_]!
      unless t.line == head.line && (Identifier.valid t.text || t.text.front.isDigit) do
        failAt path t.toSite "S_SYNTAX" "expected a literal or a place in static iteration"
      values := values.push t.text
      at_ := at_+1
      if tokens[at_]!.text == "," then at_ := at_+1
      else if tokens[at_]!.text != "]" then failAt path t.toSite "S_SYNTAX" "expected comma or ]"
    let first := at_+1
    if first >= tokens.size-1 || tokens[first]!.column <= head.column || tokens[first]!.line == head.line then
      failAt path head.toSite "S_SYNTAX" "static for requires an indented body"
    let shift := tokens[first]!.column - head.column
    let mut stop := first
    while stop < tokens.size-1 do
      if (stop == first || tokens[stop-1]!.line != tokens[stop]!.line) && tokens[stop]!.column <= head.column then break
      stop := stop+1
    for value in values do
      -- A synthetic block scopes each copy, including single-line template bodies.
      result := result.push (head.toSite.token "{")
      for j in [first:stop] do
        let t := tokens[j]!
        result := result.push {t with text := if t.text == binder.text then value else t.text,
                                      column := t.column-shift}
      result := result.push (head.toSite.token "}")
    i := stop
  return result.push tokens.back!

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

private def layout (path : String) (input : Array Token) : Except String (Array Token) := do
  let tokens := operators input
  let mut result := #[tokens[0]!.toSite.token "{"]
  let mut levels : List Nat := []
  let mut i := 0
  let mut pending := false
  while i < tokens.size - 1 do
    let first := tokens[i]!
    if pending then
      if (levels.head?).any (· ≥ first.column) then
        return ← failAt path first.toSite "S_SYNTAX" "expected an indented block"
      levels := first.column :: levels
    else if levels.isEmpty then levels := [first.column]
    else
      while levels.length > 1 && levels.head! > first.column do
        result := result.push (first.toSite.token "}")
        levels := levels.tail!
      unless levels.head! == first.column do
        return ← failAt path first.toSite "S_SYNTAX" "inconsistent indentation"
    if first.text == "{" || first.text == "}" then
      pending := false
      result := result.push first
      i := i+1
      continue
    let start := i
    while i < tokens.size - 1 && tokens[i]!.line == first.line do i := i+1
    let line := tokens.extract start i
    let arm := if line.size > 1 && line[1]!.text == "=>" then some 1 else none
    let assigned := line[1]?.any (fun t => ["=",":="].contains t.text) || line[2]?.any (·.text == "=")
    pending := (!assigned && ["if","else","while","for","with","match","retry","repeat"].contains first.text && !(first.text == "match" && line[1]?.any (·.text == "(")) && line.back!.text != ":") || arm == some (line.size-1)
    if let some recovery := line.findIdx? (·.text == "or") then
      if line[recovery+1]?.any (·.text == "return") && !pending then
        let site := line[recovery]!.toSite
        result := result ++ #[site.token "{",site.token "on",site.token "fail"] ++ line.extract (recovery+1) line.size ++
          #[site.token ";"] ++ line.extract 0 recovery ++ #[site.token ";",site.token "}"]
        continue
    if let some eq := line.findIdx? (·.text == "=") then
      if line[eq+1]?.any (·.text == "if") then
        result := result ++ (← conditionalArms path (line.extract (eq+1) line.size) (line.extract 0 (eq+1)))
        pending := false
        continue
    if pending && first.text == "if" then
      if let some at_ := line.findIdx? (fun t => ["return","fail","then"].contains t.text) then
        if line[at_]!.text == "then" then result := result ++ (← conditionalArms path line #[first.toSite.token "return"])
        else
          result := result ++ line.extract 0 at_ ++ #[first.toSite.token "{"] ++ line.extract at_ line.size ++
            #[first.toSite.token ";",first.toSite.token "}"]
        pending := false
        continue
    if let some arrow := arm then
      result := result.push (first.toSite.token "case") ++ line.extract 0 (arrow+1)
      if !pending then
        let body := line.extract (arrow+1) line.size
        let value := !["return","fail","goto","break","continue"].contains body[0]!.text && !body[1]?.any (·.text == "=")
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
    if pending then result := result.push (first.toSite.token "{")
    else if line.back!.text != ":" then result := result.push (first.toSite.token ";")
  let last := tokens.back!
  if pending then return ← failAt path last.toSite "S_SYNTAX" "expected an indented block"
  for _ in levels.drop 1 do result := result.push (last.toSite.token "}")
  return (result.push (last.toSite.token "}")).push last

/-- Bind procedure-local scalar destinations before lowering control flow.
    A definition in either arm names the same frame place. Core checks that
    every incoming edge initializes the place before a use. Explicit lets
    still introduce lexical bindings and allow shadowing. -/
private def inferredWords (tokens : Array Token) (inputs outputs : List Parameter) : Array String := Id.run do
  let mut known := Std.HashSet.ofList ((inputs ++ outputs).map (·.name))
  let mut words := #[]
  let mut i := 0
  while i < tokens.size-1 do
    let start := i
    let t := tokens[i]!
    while i < tokens.size-1 && tokens[i]!.line == t.line do i := i+1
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
              words := words.push n.text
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
    else if tokens[start+1]?.any (·.text == ",") && (tokens.extract start i).any (·.text == "if") then
      for j in [start:i] do
        let n := tokens[j]!.text
        if n == "=" then break
        if n != "," && Identifier.valid n && !known.contains n then
          -- A call can bind affine results; its own signature supplies the
          -- type. A conditional tuple contains scalar expressions.
          known := known.insert n
          words := words.push n
    else if t.text == "for" then known := known.insert tokens[start+1]!.text
    else if t.text == "static" then known := known.insert tokens[start+2]!.text
    else if Identifier.valid t.text && !known.contains t.text && !tokens[start+2]?.any (·.text == "&") &&
        (tokens[start+1]?.any (·.text == "=") ||
         tokens[start+2]?.any (·.text == "=") ||
         (tokens[start+2]?.any (·.text == "%") && tokens[start+3]?.any (·.text == "="))) then
      known := known.insert t.text
      words := words.push t.text
  return words

def lower (path : String) (file : Option String) (h : Header) (source : String)
    (firstLine : Nat) (shapes : RecordShapes) (calls : Callables) : Except String Source.Declaration := do
  let sig := h.declaration.procedure.get!.frame
  let tokens ← if h.expression.isEmpty then lexFrame path source firstLine else do
    let s := h.expression[0]!.toSite
    pure ((if h.expression[0]!.text == "if" then h.expression
      else if h.outputs.isEmpty then h.expression
      else #[s.token "return"] ++ h.expression).push (s.token "<eof>"))
  let claimed := h.inputs.filter (·.mode == "take")
  let cleanup := fun (fields : List String) =>
    claimed.filter (fun p => ["word","bool"].contains p.ty && !fields.contains p.name) |>.map (·.name)
  let logical : LogicalExits := {
    success := h.outputs.map (·.name), failure := h.failure
    clearSuccess := cleanup [], clearFailure := cleanup h.failure
    readOnly := (h.inputs.filter fun p => p.mode.isEmpty && ["word","bool"].contains p.ty).map (·.name)
  }
  let tokens ← expandStatic path tokens
  let inferred := inferredWords tokens h.inputs (sig.formals.filter (!·.live) |>.map fun f => ⟨f.name,f.type.getD "word",""⟩)
  let body ← Frame.lower path file sig (← layout path tokens) (some logical) shapes calls inferred
  return {h.declaration with body}

end Vive.Surface.Frame.Logical
