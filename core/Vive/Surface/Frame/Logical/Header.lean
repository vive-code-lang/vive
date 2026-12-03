-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Parameters

namespace Vive.Surface.Frame.Logical

abbrev Signatures := Std.HashMap String (Array Token)

structure Header where
  declaration : Source.Declaration
  outputs : List Parameter
  failure : List String
  inputs : List Parameter
  expression : Array Token
  deriving Inhabited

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
  let some first := tokens[i]? | return tokens
  if ["(",":","<eof>"].contains first.text then return tokens
  let mut out := (tokens.extract 0 i).push (first.toSite.token "(")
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
  let name := ts[1]?.getD ts.back!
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
  if !qualifier.isEmpty && i < tokens.size then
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

end Vive.Surface.Frame.Logical
