-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Parser
import Vive.Surface.Frame.Family
import Vive.Surface.Frame.Codes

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

private inductive HeaderPart where
  | places | inputs | results

private def parameterMode : HeaderPart → Parse String
  | .places => pure ""
  | .results => do discard <| Surface.accept "?"; return ""
  | .inputs => do
    if ← Surface.accept "?" then return "out"
    if Identifier.valid (← Surface.peekAt 1).text && ["edit","take","val"].contains (← Surface.peek).text then
      return (← Surface.take).text
    return ""

private def parameters (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) : Parse (List Parameter) := do
  let mut fields := #[]
  while !stop.contains (← Surface.peek).text do
    let mode ← parameterMode part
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
    let xs ← parameters ["<eof>"] .places {}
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

private def argumentStart (tokens : Array Token) : Nat := Id.run do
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
  return i

/-- Read an optional body modifier before normalizing the signature. It
    never contributes to the procedure's ABI or call permissions. -/
def arithmeticHeader (path : String) (tokens : Array Token) :
    Except String (Array Token × Option WordArithmetic × Nat) := do
  let i := argumentStart tokens
  let tokens := if tokens[i]?.any (·.text == "[") && tokens[i+1]?.any (·.text == "deadlock_free") &&
      tokens[i+2]?.any (·.text == "]") then tokens.extract 0 i ++ tokens.extract (i+3) tokens.size else tokens
  let some marker := tokens[i]? | return (tokens, none, 0)
  unless marker.text == "[" do
    let last := tokens[i-1]!
    return (tokens, none, last.column + last.text.length)
  let mode ← match tokens[i+1]?.map (·.text), tokens[i+2]?.map (·.text) with
    | some "checked", some "]" => pure Vive.Source.WordArithmetic.checked
    | some "wrapping", some "]" => pure Vive.Source.WordArithmetic.wrapping
    | _, _ => failAt path marker.toSite "S_SYNTAX" "expected [checked] or [wrapping]"
  return (tokens.extract 0 i ++ tokens.extract (i+3) tokens.size, some mode, 0)

/-- Direct signatures put default-typed parameters next to their modes.
    A new mode or the end of a type annotation starts the next parameter group.
    Commas can end a group explicitly. Normalize once so both source forms use
    the same place, ownership and ABI elaboration. -/
private def signaturePlaces (tokens : Array Token) : Array Token := Id.run do
  let mut i := argumentStart tokens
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

def parseHeader (file : Option String) (defaults : PlaceTypes) : Parse Header := do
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
  let declared ← parameters [")"] .inputs defaults
  Surface.expect ")"
  let inputs := declared.filter (·.mode != "out")
  let explicit := declared.filter (·.mode == "out")
  let byName := Std.HashMap.ofList (declared.map fun p => (p.name,p))
  let types := { defaults with named := declared.foldl (fun env p => env.insert p.name p.ty) defaults.named }
  let outputs ← if ← Surface.accept "->" then parameters ["!","=","<eof>"] .results types else pure []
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
  let logical : Source.LogicalCall := {
    edits := (inputs.filter (·.mode == "edit")).map (·.name)
    consumed := returned.map (·.name)
    success := outputs.map (·.name), failure := failure.toList }
  let frame := {frame with requiredReadOnly, logical := some logical}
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

def parseTokens (path : String) (file : Option String) (input : Array Token)
    (signatures : Signatures := {}) (defaults : PlaceTypes := {}) (qualifier := "") : Except String Header := do
  let mut tokens := input
  let mut provider := none
  let exported := tokens[0]!.text == "pub"
  if exported then tokens := tokens.extract 1 tokens.size
  let visibility := if exported then [] else ["private"]
  if tokens[0]!.text == "extern" then
    let site := tokens[0]!
    unless tokens[1]!.text == "c" do failAt path site.toSite "S_SIGNATURE" "expected extern c"
    let some binding := tokens.findIdx? (·.text == "=") |
      failAt path site.toSite "S_SIGNATURE" "expected = followed by a C symbol"
    unless Identifier.valid tokens[binding+1]!.text do
      failAt path site.toSite "S_SIGNATURE" "expected = followed by a C symbol"
    let suffix : Parse (List String) := do
      let callback ← if ← Surface.accept "via" then
          pure ["via",← parseWord ["effect","nowait","<eof>"]] else pure []
      let mark ← Surface.peek
      if ["effect","nowait"].contains mark.text then
        discard Surface.take
        return callback ++ [mark.text,← parseWord ["<eof>"]]
      Surface.expect "<eof>"
      return callback
    let (callback,_) ← Pass.finish suffix {path,tokens,pos := binding+2}
    let mode := if Identifier.valid tokens[3]!.text then tokens[2]!.text else ""
    let (start, contract) := match mode with
      | "noescape" => (3, ["nounwind", mode])
      | "threadsafe" =>
        if tokens[3]!.text == "noescape" && Identifier.valid tokens[4]!.text then
          (4, [mode, "nounwind", "noescape"])
        else (3, [mode, "nounwind"])
      | "transfer" => (3, [mode, "nounwind"])
      | _ => (2, ["nounwind"])
    provider := some (contract, tokens[binding+1]!.text, callback)
    tokens := #[site.toSite.token "fn"] ++
      tokens.extract start binding ++ #[tokens.back!]
  let start := argumentStart tokens
  let deadlockFree := provider.isNone && tokens[start]?.any (·.text == "[") &&
    tokens[start+1]?.any (·.text == "deadlock_free")
  let (raw,mode,column) ← if provider.isNone then arithmeticHeader path tokens else pure (tokens,none,0)
  tokens := raw
  let i := if ["private","policy"].contains tokens[0]!.text then 3 else 2
  if tokens[i]?.any (·.text == ":") then
    let site := tokens[i+1]!
    let some sig := signatures[site.text]? | failAt path site.toSite "S_SIGNATURE" s!"unknown signature '{site.text}'"
    tokens := tokens.extract 0 i ++ sig ++ tokens.extract (i+2) tokens.size
  unless qualifier.isEmpty do
    let name := tokens[i-1]!
    tokens := tokens.set! (i-1) {name with text := qualifier ++ name.text}
  let h := (← Pass.finish (parseHeader file defaults) {path,tokens := signaturePlaces tokens}).1
  let some (contract, externalName, callback) := provider |
    let header := h.declaration.header
    let i := header.words.idxOf "proc" + 2 + (if h.declaration.procedure.get!.cold then 1 else 0)
    let header := if deadlockFree then
      {header with content := .text (header.words.take i ++ ["deadlock_free"] ++ header.words.drop i)}
      else header
    return {h with declaration := {h.declaration with header, wordArithmetic := mode, arithmeticColumn := column}}
  let proc := h.declaration.procedure.get!
  if proc.cold || !h.expression.isEmpty then
    failAt path tokens[0]!.toSite "S_SIGNATURE" "foreign procedures take a signature and a C symbol"
  let words := visibility ++ ["foreign","trusted"] ++ contract ++ ["proc",proc.name,"c",externalName] ++ callback ++
    h.declaration.header.words.drop 2
  return {h with declaration := {h.declaration with header := {h.declaration.header with content := .text words}}}

def header (path : String) (file : Option String) (line : Nat) (text : String)
    (signatures : Signatures := {}) (defaults : PlaceTypes := {}) (qualifier := "") : Except String Header := do
  parseTokens path file (← lexFrame path text line) signatures defaults qualifier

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
partial def expandStatic (codes : Codes) (path : String) (tokens : Array Token) : Except String (Array Token) := do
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
      let (f,c) ← Pass.finish (familyHeader (some codes)) {path,tokens,pos := i}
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
    let template := rowTemplate (tokens.extract first stop)
    for row in family.rows do
      let bindings := Std.HashMap.ofList (family.names.toList.zip row.toList)
      -- A synthetic block scopes each copy, including single-line template bodies.
      result := result.push ({head with column := head.column-removed}.toSite.token "{")
      let rowTokens := template.map fun t =>
        {t with text := bindName bindings t.text, column := t.column-shift-removed}
      let body ← expandStatic codes path (rowTokens.push tokens.back!)
      result := result ++ body.pop
      result := result.push ({head with column := head.column-removed}.toSite.token "}")
    i := stop
  return result.push tokens.back!

/-- Statement operands can be separated by whitespace when each is a single
    place, literal, or forwarded range. Keep selectors, windows and generic
    arguments attached to their root. The normal call binder owns the modes,
    fresh results and failure continuation in either spelling. -/
def placeCalls (tokens : Array Token) : Array Token := Id.run do
  let mut result := #[]
  let mut copied := 0
  let mut i := 0
  while i+1 < tokens.size do
    let first := tokens[i]!
    -- A static list may span physical lines. Leave every row intact for
    -- familyHeader, even when the first two symbols look like a call.
    if first.text == "static" && tokens[i+1]!.text == "for" &&
        (tokens[i+2]?.any (·.text == "(") || tokens[i+4]?.any (·.text == "[")) then
      while i+1 < tokens.size && tokens[i]!.text != "]" do i := i+1
      i := i+1
      continue
    let start := i
    i := i+1
    while i+1 < tokens.size && tokens[i]!.line == first.line do i := i+1
    let mut head := if ["invoke","isolated"].contains first.text then start+1 else start
    if first.text == "permit" && tokens[start+1]!.text == "[" then
      while head < i && tokens[head]!.text != "]" do head := head+1
      head := head+1
      if head < i && tokens[head]!.text == "invoke" then head := head+1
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

private def transfers := ["return","fail","goto","break","continue"]

namespace Layout

/-- Close deeper blocks at the first token of the next line. The
    current column and its parents form a nonempty indentation stack. -/
def align (path : String) (first : Token) (level : Nat) (parents : List Nat) (out : Array Token) :
    Except String (Array Token × List Nat) :=
  if level == first.column then .ok (out,parents)
  else match parents with
    | above :: rest =>
      if first.column < level then align path first above rest (out.push (first.toSite.token "}"))
      else mismatch
    | [] => mismatch
where
  mismatch := failAt path first.toSite "S_SYNTAX" s!"inconsistent indentation, align this statement at column {level}"

/-- Find the next physical line, stopping before the final marker.
    The flag records a possible qualified code name in this line. -/
def scan (tokens : Array Token) (row : Nat) (codes : Bool) (pos : Nat) (qualified : Bool) : Nat × Bool :=
  if h : pos+1 < tokens.size then
    let tok := tokens[pos]
    if tok.line == row then
      let found := if codes && !qualified then
        if tok.text == ":" then tokens[pos+1].text == ":" else tok.text.contains ':'
      else qualified
      scan tokens row codes (pos+1) found
    else (pos,qualified)
  else (pos,qualified)
termination_by tokens.size-pos

theorem scan_forward (tokens row codes pos qualified) : pos ≤ (scan tokens row codes pos qualified).1 := by
  rw [scan]
  split
  · dsimp only
    split
    · exact Nat.le_trans (Nat.le_succ _) (scan_forward _ _ _ _ _)
    · exact Nat.le_refl _
  · exact Nat.le_refl _
termination_by tokens.size-pos

theorem scan_progress (active : pos+1 < tokens.size) :
    pos < (scan tokens tokens[pos].line codes pos false).1 := by
  rw [scan,dif_pos active]
  simp only [beq_self_eq_true,↓reduceIte]
  exact scan_forward _ _ _ _ _

inductive Ending where
  | complete
  | semi (site : Site)
  | block (header : Token)

structure Emission where
  tokens : Array Token
  ending : Ending

/-- Expand one logical line. A complete form already carries its own
    terminators. An ordinary statement needs a semicolon, and a block
    header contributes an opening brace at its authored site. -/
def emit (path : String) (line : Array Token) (indented : Bool) : Except String Emission := do
  let mut result := #[]
  let first := line[0]!
  let arm := if line[1]?.any (·.text == "=>") then some 1
    else if line[1]?.any (fun t => t.text == "|" || t.text == "(") then line.findIdx? (·.text == "=>") else none
  let assigned := line[1]?.any (fun t => ["=",":="].contains t.text) || line[2]?.any (·.text == "=")
  let pending := (!assigned && ["if","else","while","for","with","match","retry","repeat"].contains first.text && !(first.text == "match" && line[1]?.any (·.text == "(")) && line.back!.text != ":") || arm == some (line.size-1) ||
    (indented && first.text == "let" && line.any (·.text == "fn")) ||
    (first.text == "on" && line.size == 2 && line.back!.text == "fail")
  if let some recovery := line.findIdx? (·.text == "or") then
    if line[recovery+1]?.any (·.text == "return") && !pending then
      let site := line[recovery]!.toSite
      result := #[site.token "{",site.token "on",site.token "fail"] ++ line.extract (recovery+1) line.size ++
        #[site.token ";"] ++ line.extract 0 recovery ++ #[site.token ";",site.token "}"]
      return ⟨result,.complete⟩
  if let some eq := line.findIdx? (·.text == "=") then
    if line[eq+1]?.any (·.text == "if") &&
        (eq == 1 || line[1]?.any (·.text == ",") || line[1]?.any (·.text == ".")) then
      result ← conditionalArms path (line.extract (eq+1) line.size) (line.extract 0 (eq+1))
      return ⟨result,.complete⟩
  if pending && first.text == "if" then
    -- With an indented body a transfer name may occur as a place in the condition.
    let exits := if indented then ["return","fail"] else transfers
    if let some at_ := statementBoundary line ("then" :: exits) then
      if line[at_]!.text == "then" then result ← conditionalArms path line #[first.toSite.token "return"]
      else
        result := line.extract 0 at_ ++ #[first.toSite.token "{"] ++ line.extract at_ line.size ++
          #[first.toSite.token ";",first.toSite.token "}"]
      return ⟨result,.complete⟩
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
        return ⟨result,.complete⟩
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
      return ⟨result,.complete⟩
  else if line.size ≥ 3 && line[2]!.text == "=" &&
      ["+","-","*","/","%","+%","-%","*%","&","|","^","<<",">>","<<%",">>%"].contains line[1]!.text then
    result := #[first,line[2]!,first,line[1]!,first.toSite.token "("] ++ line.extract 3 line.size
    result := result.push (line.back!.toSite.token ")")
  else result := line
  if pending then return ⟨result,.block first⟩
  if line.back!.text != ":" then return ⟨result,.semi first.toSite⟩
  return ⟨result,.complete⟩

def finish (eof : Token) (parents : List Nat) (out : Array Token) :=
  let close := eof.toSite.token "}"
  let out := parents.foldl (fun xs _ => xs.push close) out
  (out.push close).push eof

/-- Resolve any family labels, and require a deeper child for a block
    header. The pending delimiter still carries the header's location. -/
def render (path : String) (tokens : Array Token) (codes : Codes) (start stop : Nat)
    (qualified : Bool) : Except String Emission := do
  let line := tokens.extract start stop
  let input := if qualified then codes.resolve path line else .ok line
  let line ← input
  let indented := stop+1 < tokens.size && tokens[stop]!.column > line[0]!.column
  let emission ← emit path line indented
  if let .block first := emission.ending then
    unless indented do
      return ← failAt path first.toSite "S_SYNTAX"
        s!"expected an indented block after '{first.text}', start its body beyond column {first.column}"
  return emission

def Emission.write (e : Emission) (out : Array Token) :=
  let out := out ++ e.tokens
  match e.ending with
  | .complete => out
  | .semi site => out.push (site.token ";")
  | .block first => out.push (first.toSite.token "{")

def Ending.opens : Ending → Bool
  | .block _ => true
  | _ => false

/-- Assemble braced syntax from consecutive input lines. An explicit
    brace at a line head passes through at its original location. -/
def walk (path : String) (tokens : Array Token) (codes : Codes) (hasCodes : Bool)
    (pos level : Nat) (parents : List Nat) (out : Array Token) : Except String (Array Token) := do
  if active : pos+1 < tokens.size then
    let head := tokens[pos]
    let (out,parents) ← align path head level parents out
    if head.text == "{" || head.text == "}" then
      walk path tokens codes hasCodes (pos+1) head.column parents (out.push head)
    else
      have progress : pos < (scan tokens tokens[pos].line hasCodes pos false).1 := scan_progress active
      let row := scan tokens head.line hasCodes pos false
      let stop := row.1
      let emission ← render path tokens codes pos stop row.2
      let level := if emission.ending.opens then tokens[stop]!.column else head.column
      let parents := if emission.ending.opens then head.column :: parents else parents
      walk path tokens codes hasCodes stop level parents (emission.write out)
  else return finish tokens.back! parents out
termination_by tokens.size-pos
decreasing_by all_goals omega

def read (path : String) (tokens : Array Token) (codes : Codes) : Except String (Array Token) :=
  let first := tokens[0]!
  walk path tokens codes (!codes.direct.isEmpty || codes.indirect.isSome) 0 first.column [] #[first.toSite.token "{"]

end Layout

def Header.exits (h : Header) (arithmetic : WordArithmetic := .checked)
    (qualifier := "") : Except String LogicalExits := do
  let procedure := h.declaration.procedure.get!
  let claimed := h.inputs.filter (·.mode == "take")
  let cleanup := fun (fields : List String) =>
    claimed.filter (fun p => !fields.contains p.name) |>.map (·.name)
  let floatParam ← if procedure.name.contains ':' then do
    let d ← Core.declaredProc procedure.name
    pure (if d.floatFamily then d.params.head? else none)
    else pure none
  return {
    floatParam, qualifier
    arithmetic := h.declaration.wordArithmetic.getD arithmetic
    success := h.outputs.map (·.name), failure := h.failure
    clearSuccess := cleanup (h.outputs.map (·.name)), clearFailure := cleanup h.failure
    declaration := h.declaration.header
    readOnly := (h.inputs.filter fun p => p.mode.isEmpty).map (·.name)
  }

def prepareBody (path : String) (tokens : Array Token) (codes : Codes) := do
  let expanded ← expandStatic codes path (placeCalls tokens)
  Layout.read path expanded codes

def Header.expressionBody (h : Header) (path : String) (codes : Codes := {}) : Except String (Array Token) := do
  let s := h.expression[0]!.toSite
  let body := if h.expression[0]!.text == "if" || h.outputs.isEmpty then h.expression
    else #[s.token "return"] ++ h.expression
  prepareBody path (body.push (s.token "<eof>")) codes

def Header.body (h : Header) (path source : String) (firstLine : Nat) (codes : Codes := {}) : Except String (Array Token) := do
  if h.expression.isEmpty then prepareBody path (← lexFrame path source firstLine) codes
  else h.expressionBody path codes

end Vive.Surface.Frame.Logical
