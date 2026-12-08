-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Frames
import Vive.Surface.Frame.Logical.Provider

namespace Vive.Surface.Frame.Logical

/-- Signature-only declarations reject any top-level initializer.
    When reading types, include refusal slots after a result default. -/
def bodyMarker? (ts : Array Token) (results := false) : Option Nat := Id.run do
  let mut depth := 0
  for t in ts, i in [:ts.size] do
    if depth == 0 && Direct.bodyMarker ts i t.text results then return some i
    depth := Direct.nesting depth t.text
  return none

def hasBodyMarker (ts : Array Token) := (bodyMarker? ts).isSome

def checkSignature (path : String) (ts : Array Token) (defaults : PlaceTypes) : Except String (String × Array Token) := do
  let name := ts[1]?.getD ts.back!
  unless Surface.validName name.text do
    failAt path name.toSite "S_SIGNATURE" "expected a named procedure signature"
  let signature := ts.extract 2 (ts.size-1)
  if hasBodyMarker signature then failAt path name.toSite "S_SIGNATURE" "signature cannot have a body"
  let tokens := signaturePlaces (#[name.toSite.token "fn",name] ++ signature ++ #[ts.back!])
  discard <| Pass.finish (parseHeader none defaults) {path,tokens}
  return (name.text,tokens.extract 2 (tokens.size-1))

def expandNamed (path : String) (table : Signatures) (tokens : Array Token) (i : Nat) : Except String (Array Token) := do
  unless tokens[i]?.any (·.text == ":") do return tokens
  let site := tokens[i+1]!
  let some sig := table[site.text]? | failAt path site.toSite "S_SIGNATURE" s!"unknown signature '{site.text}'"
  if tokens[i+2]?.any (·.text == "=>") then
    failAt path tokens[i+2]!.toSite "S_SIGNATURE" "use '=' for the body of a named signature"
  return tokens.extract 0 i ++ sig ++ tokens.extract (i+2) tokens.size

namespace InputGroup

def eligible (sig : Array Token) : Bool :=
  sig.size > 2 && sig[0]!.text == "(" && sig.back!.text == ")" &&
    !(sig.any fun t => ["?", "%", "!", "->"].contains t.text)

def contents (sig : Array Token) : List Token :=
  let stop := if sig[sig.size-2]?.any (·.text == ",") then sig.size-2 else sig.size-1
  (sig.extract 1 stop).toList

def opening (table : Signatures) (defaults : PlaceTypes) (ts : List Token) :=
  ts[1]?.any (·.text == ":") ||
    ts.head?.any fun name => defaults.named.contains name.text && !table.contains name.text

def item (path : String) (table : Signatures) (name : Token) (rest : List Token) : Except String (Array Token) := do
  unless rest.head?.any (fun next => next.text == "," || next.text == ")") do
    failAt path name.toSite "S_SIGNATURE" "an input signature must occupy a whole group"
  let some sig := table[name.text]? | failAt path name.toSite "S_SIGNATURE" s!"unknown signature '{name.text}'"
  unless eligible sig do
    failAt path name.toSite "S_SIGNATURE" "expected a nonempty signature with inputs only"
  return sig

/-- Splice whole input groups. The closing parenthesis and everything
    after it belong to the caller, including any expression forwarding. -/
def scan (path : String) (table : Signatures) (defaults : PlaceTypes) (depth : Nat) (start : Bool) :
    List Token → Except String (List Token)
  | [] => .ok []
  | t :: ts => do
    if depth == 0 && t.text == ")" then return t :: ts
    if start && t.text == ".." then
      if let root :: sep :: name :: rest := ts then
        if sep.text == ":" && table.contains name.text then
          let sig ← item path table name rest
          return t.toSite.token "<inputs>" :: root :: sig.toList ++ (← scan path table defaults 0 false rest)
      unless opening table defaults ts do
        let name :: rest := ts | failAt path t.toSite "S_SIGNATURE" "expected an input signature"
        let sig ← item path table name rest
        return contents sig ++ (← scan path table defaults 0 false rest)
    return t :: (← scan path table defaults (Direct.nesting depth t.text) (depth == 0 && t.text == ",") ts)
termination_by xs => xs.length

def expand (path : String) (table : Signatures) (defaults : PlaceTypes) (ts : Array Token) : Except String (Array Token) := do
  let ts := signaturePlaces ts
  let i := argumentStart ts
  unless ts[i]?.any (·.text == "(") && ts.any (·.text == "..") do return ts
  let tail ← scan path table defaults 0 true (ts.extract (i+1) ts.size).toList
  return ts.extract 0 (i+1) ++ tail.toArray

/-- Attach the protocol's expanded input group to a normalized method. Each
    argument retains its original source token, including the group prefix. -/
def prepend (shared ts : Array Token) : Array Token := Id.run do
  if shared.isEmpty then return ts
  let i := argumentStart ts
  let some token := ts[i]? | return ts
  let start := ts.extract 0 i
  if token.text == "<eof>" then
    return start.push (token.toSite.token "(") ++ shared ++ #[token.toSite.token ")", token]
  if token.text != "(" then return ts
  let mut middle := start.push token ++ shared
  if ts[i+1]?.any (·.text != ")") then middle := middle.push (token.toSite.token ",")
  return middle ++ ts.extract (i+1) ts.size

end InputGroup

/-- Expand earlier groups once, when the signature enters the lexical table. -/
def signatureTokens (path : String) (ts : Array Token) (defaults : PlaceTypes) (table : Signatures) :
    Except String (String × Array Token) := do
  checkSignature path (← InputGroup.expand path table defaults ts) defaults

def signatureScope (s : HeaderScope) (path : String) (ts : Array Token) :
    Except String HeaderScope := do
  if ts[1]?.any (·.text == ":") || ts[1]?.any (·.text == "edit") && ts[2]?.any (·.text == ":") then
    let (defaults,_) ← Pass.finish (signatureDefaults s.defaults) {path,tokens := ts}
    return {s with defaults}
  let (n,sig) ← signatureTokens path ts s.defaults s.signatures
  if s.signatures.contains n then
    failAt path ts[0]!.toSite "S_SIGNATURE" s!"duplicate signature '{n}'"
  return {s with signatures := s.signatures.insert n sig}

def signature (path : String) (line : Nat) (text : String) (defaults : PlaceTypes) (table : Signatures) :
    Except String (String × Array Token) := do
  signatureTokens path (← lexFrame path text line) defaults table

def qualify (tokens : Array Token) (index : Nat) (qualifier : String) : Array Token :=
  if !qualifier.isEmpty && index+1 < tokens.size then
    tokens.modify index (fun name => {name with text := qualifier ++ name.text})
  else tokens

def substitute (path : String) (tokens : Array Token) (signatures : Signatures) (defaults : PlaceTypes) (qualifier : String) :
    Except String (Array Token) := do
  let index := nameIndex tokens
  let named ← expandNamed path signatures tokens (index+1)
  return qualify (← InputGroup.expand path signatures defaults named) index qualifier

def decorate (prepared : Prepared) (h : Header) : Header :=
  let header := h.declaration.header
  let i := header.words.idxOf "proc" + 2 + (if h.declaration.procedure.get!.cold then 1 else 0)
  let header := if prepared.progress then
    {header with content := .text (header.words.take i ++ ["deadlock_free"] ++ header.words.drop i)}
    else header
  {h with declaration := {h.declaration with header,peer? := prepared.peer?,wordArithmetic := prepared.mode,arithmeticColumn := prepared.column}}

def asForeign (provider : Provider) (h : Header) : Header :=
  let vis := if provider.exported then [] else ["private"]
  let words := vis ++ ["foreign","trusted"] ++ provider.contract ++
    ["proc",h.declaration.procedure.get!.name] ++ provider.target ++ h.declaration.header.words.drop 2
  {h with declaration := {h.declaration with header := {h.declaration.header with content := .text words}}}

def completeHeader (path : String) (tokens : Array Token) (p : Prepared) (h : Header) : Except String Header := do
  let some provider := p.provider | return decorate p h
  if h.declaration.procedure.get!.cold || !h.expression.isEmpty || hasBodyMarker p.tokens then
    failAt path tokens[0]!.toSite "S_SIGNATURE" "foreign procedures take a signature and binding without a body or cold marker"
  return asForeign provider h

def parseTokens (path : String) (file : Option String) (input : Array Token)
    (signatures : Signatures := {}) (defaults : PlaceTypes := {}) (qualifier := "")
    (shared : Array Token := #[]) : Except String Header := do
  let prepared ← prepareHeader path input
  let tokens := InputGroup.prepend shared (← substitute path prepared.tokens signatures defaults qualifier)
  let h := (← Pass.finish (parseHeader file defaults) {path,tokens}).1
  completeHeader path tokens prepared {h with headers := ⟨signatures,defaults⟩}

/-- Exclude roots shadowed by a local formal or another group. -/
def Header.visibleInputs (h : Header) (outer : Source.InputGroups) : Source.InputGroups := Id.run do
  let inner := h.inputGroups
  if outer.widths.isEmpty then return inner
  let formals := h.declaration.procedure.get!.frame.formals
  let shadow := formals.filterMap fun f =>
    if outer.widths.contains f.name then some f.name
    else (outer.paths[f.name]?).bind List.head?
  if inner.widths.isEmpty && shadow.isEmpty then return outer
  let hidden := Std.HashSet.ofList shadow
  let visible := outer.paths.toList.filter fun (_,path) =>
    !inner.widths.contains path.head! && !hidden.contains path.head!
  return .ofPaths (inner.paths.toList ++ visible)

/-- A hidden group's physical slots remain available to earlier workers
    but cannot become captures under their generated names. -/
def Header.hides (h : Header) (outer : Source.InputGroups) (name : String) : Bool :=
  h.inputGroups.widths.contains name ||
    (outer.paths.contains name && !h.inputGroups.paths.contains name)

def localHeader (path : String) (file : Option String) (scope : HeaderScope)
    (fn : Token) (worker : String) (params : Array Token) :=
  let t := fn.toSite.token
  parseTokens path file (#[t "private", fn, t worker] ++ params ++ #[t "<eof>"]) scope.signatures scope.defaults

def header (path : String) (file : Option String) (line : Nat) (text : String)
    (signatures : Signatures := {}) (defaults : PlaceTypes := {}) (qualifier := "") : Except String Header := do
  parseTokens path file (← lexFrame path text line) signatures defaults qualifier

end Vive.Surface.Frame.Logical
