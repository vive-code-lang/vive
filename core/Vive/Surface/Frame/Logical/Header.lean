-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Procedure
import Vive.Surface.Frame.Logical.Frames
import Vive.Surface.Frame.Logical.Provider

namespace Vive.Surface.Frame.Logical

def hasBodyMarker (ts : Array Token) := (bodyMarker? ts).isSome

/-- InputGroup.expand has already normalized the signature and spliced
    its dependencies. Keep the original groups and their source sites. -/
def signatureHeader (path : String) (ts : Array Token) : Except String (Array Token) := do
  let name := ts[1]?.getD ts.back!
  unless Surface.validName name.text do
    failAt path name.toSite "S_SIGNATURE" "expected a named procedure signature"
  return ts

def headerParams (path : String) (tokens : Array Token) : List String := Id.run do
  let i := nameIndex tokens
  unless tokens[i+1]?.any (·.text == "<") do return []
  let .ok (name,_) _ := procedureName {path,tokens,pos := i} | return []
  let .ok fn := Core.declaredProc name | return []
  return fn.params

def headerCursor (path : String) (tokens : Array Token) (typeName? : Option TypeLookup)
    (params := headerParams path tokens) : Cursor :=
  let typeName? := if params.isEmpty then typeName? else typeName?.map (TypeLookup.shadow params)
  {path,tokens,typeName?}

/-- The header parser consumes the sentinel for a declaration and stops
    at the body marker for an implementation. Defaults belong to the header. -/
def readSignature (path : String) (tokens : Array Token) (defaults : PlaceTypes)
    (typeName? : Option TypeLookup := none) : Except String Header := do
  let params := headerParams path tokens
  let (h,c) ← Pass.finish (parseHeader none (defaults.bindParams params)) (headerCursor path tokens (typeName?.map deferred) params)
  unless c.pos == c.tokens.size do
    failAt path tokens[1]!.toSite "S_SIGNATURE" "signature cannot have a body"
  return h

def checkSignature (path : String) (ts : Array Token) (defaults : PlaceTypes) : Except String (String × Array Token) := do
  let name := (ts[1]?.getD ts.back!).text
  let tokens ← signatureHeader path ts
  discard <| readSignature path tokens defaults
  return (name,tokens.extract 2 (tokens.size-1))

/-- Separate the group's namespace from callable declaration families. -/
def publicKey (name : String) := ".." ++ name

def captured (name : Token) : Array Token :=
  let t := name.toSite.token
  #[t "(",t "<captured>",name,t ")"]

/-- Literal signatures belong to their definition. A supplied name or
    the declaration of a sibling in this same copy uses the local table. -/
def signatureFor? (table : Signatures) (defaults : PlaceTypes) (name : Token) : Option SignatureTemplate := Id.run do
  let local_ := table[name.text]?
  if let some issuer := defaults.issuer? then
    let sibling := local_.bind fun s => s.tokens[0]?.map (·.toSite)
    if let some origin := issuer.origin? name.toSite sibling then return issuer.lookup? (some origin) name
  return local_ <|> defaults.issuer?.bind (·.lookup? none name) <|> (defaults.groups.find? (none,name.text)).map fun _ => {tokens := captured name}

def groupTokens? (table : Signatures) (defaults : PlaceTypes) (name : Token) :=
  (signatureFor? table defaults name).map (·.tokens)

def publicGroup (name : Token) := captured (name.toSite.token (publicKey name.text))

/-- A placement hint follows the type parameters even when the
    procedure supplies the hint and its signature supplies the types. -/
def namedPrefix (tokens : Array Token) (i : Nat) (sig : Array Token) : Array Token :=
  if i > nameIndex tokens + 1 && tokens[i-1]?.any (·.text == "cold") then
    let j := if sig[0]?.any (·.text == "<") then Direct.afterTypes sig 0 0 else 0
    let rest := if sig[j]?.any (·.text == "cold") then j+1 else j
    let head := tokens.extract 0 (i-1) ++ sig.extract 0 j
    head.push tokens[i-1]! ++ sig.extract rest sig.size
  else tokens.extract 0 i ++ sig

/-- A named signature supplies every exit, including the empty one.
    Its body marker must not create an anonymous result. -/
def namedBody (tail : Array Token) : Array Token :=
  tail.modify 0 fun t => if t.text == "=>" then { t with text := "<body>" } else t

private def appendMember (root field : Token) : Token :=
  {root with text := root.text ++ "." ++ field.text}

/-- A qualified signature occupies one group. Keep the root's location
    and count the suffix tokens so the caller retains its own body. -/
def signaturePath (root : Token) (tail : List Token) (used := 0) : Token × Nat :=
  match tail with
  | dot :: field :: rest =>
    if dot.text == "." then
      signaturePath (appendMember root field) rest (used+2)
    else (root,used)
  | _ => (root,used)

/-- Closing a contract visits each token. Read only its dotted suffix. -/
def signatureAt (tokens : Array Token) (i : Nat) : Token × Nat := Id.run do
  let mut root := tokens[i]!
  let mut used := 0
  for j in [i+1:tokens.size-1:2] do
    if tokens[j]!.text != "." then break
    root := appendMember root tokens[j+1]!
    used := used + 2
  return (root,used)

def boundTypeToken (params : List String) (t : Token) :=
  match t.role with
  | .signatureType key => {t with role := .signatureType (TypeNames.bindVariable params key key)}
  | _ => t

/-- A shared header can borrow a type parameter from the procedure or
    its enclosing interface or function. Its known nominals stay fixed. -/
def boundSignature (defaults : PlaceTypes) (tokens : Array Token) (i : Nat) (sig : Array Token) :=
  let params := if tokens[nameIndex tokens+1]?.any (·.text == "<") then
    headerParams "" (namedPrefix tokens i sig) else defaults.parameters
  if params.isEmpty then sig else sig.map (boundTypeToken params)

def expandNamed (path : String) (table : Signatures) (defaults : PlaceTypes) (tokens : Array Token) (i : Nat) : Except String (Array Token) := do
  unless tokens[i]?.any (·.text == ":") do return tokens
  let (site,suffix) := signatureAt tokens (i+1)
  let some sig := groupTokens? table defaults site | failAt path site.toSite "S_SIGNATURE" s!"unknown signature '{site.text}'"
  if tokens[nameIndex tokens+1]?.any (·.text == "<") && sig[0]?.any (·.text == "<") then
    failAt path site.toSite "S_SIGNATURE" s!"signature '{site.text}' already supplies the procedure's type parameters"
  return namedPrefix tokens i (boundSignature defaults tokens i sig) ++ namedBody (tokens.extract (i+2+suffix) tokens.size)

namespace InputGroup

def eligible (sig : Array Token) : Bool :=
  sig.size > 2 && sig[0]!.text == "(" && sig.back!.text == ")" && !hasMasks sig 0 &&
    !(sig.any fun t => ["?", "%", "!", "->"].contains t.text)

def contents (sig : Array Token) : Array Token :=
  let stop := if sig[sig.size-2]?.any (·.text == ",") then sig.size-2 else sig.size-1
  sig.extract 1 stop

def opening (table : Signatures) (defaults : PlaceTypes) (ts : List Token) :=
  ts[1]?.any (fun t => t.text == ":" || t.text == "?") ||
    ts.head?.any fun name => defaults.named.contains name.text && !(groupTokens? table defaults (signaturePath name ts.tail).1).isSome

def item (path : String) (table : Signatures) (defaults : PlaceTypes) (name : Token) (rest : List Token) : Except String (Array Token) := do
  unless rest.head?.any (fun next => next.text == "," || next.text == ")") do
    failAt path name.toSite "S_SIGNATURE" "an input signature must occupy a whole group"
  let some sig := groupTokens? table defaults name | failAt path name.toSite "S_SIGNATURE" s!"unknown signature '{name.text}'"
  unless eligible sig do
    failAt path name.toSite "S_SIGNATURE" "expected a nonempty signature with inputs only"
  return sig

/-- A splice replaces a whole input group. Return the replacement
    and the number of tokens consumed after the range marker. -/
def splice (path : String) (table : Signatures) (defaults : PlaceTypes) (t : Token)
    (ts : List Token) : Except String (Option (Nat × Array Token)) := do
  unless opening table defaults ts do
    let name :: rest := ts | failAt path t.toSite "S_SIGNATURE" "expected an input signature"
    let (site,n) := signaturePath name rest
    let sig ← item path table defaults site (rest.drop n)
    return some (n+1, contents sig)
  if let root :: sep :: name :: rest := ts then
    if sep.text == ":" then
      let (site,n) := signaturePath name rest
      if (groupTokens? table defaults site).isSome then
        let sig ← item path table defaults site (rest.drop n)
        return some (n+3, #[t.toSite.token "<inputs>", root] ++ sig)
  return none

/-- Leave the closing parenthesis and expression forwarding intact. -/
def scan (path : String) (table : Signatures) (defaults : PlaceTypes) (depth : Nat) (start : Bool) :
    List Token → Array Token → Except String (Array Token)
  | [], out => .ok out
  | t :: ts, out =>
    if depth == 0 && t.text == ")" then .ok (out ++ (t :: ts).toArray) else
    match if start && t.text == ".." then splice path table defaults t ts else .ok none with
    | .error why => .error why
    | .ok (some (n,next)) => scan path table defaults 0 false (ts.drop n) (out ++ next)
    | .ok none => scan path table defaults (Direct.nesting depth t.text) (depth == 0 && t.text == ",") ts (out.push t)
termination_by xs _ => xs.length

def expand (path : String) (table : Signatures) (defaults : PlaceTypes) (ts : Array Token) : Except String (Array Token) := do
  let ts := signaturePlaces ts
  let i := argumentStart ts
  unless ts[i]?.any (·.text == "(") && ts.any (·.text == "..") do return ts
  scan path table defaults 0 true (ts.extract (i+1) ts.size).toList (ts.extract 0 (i+1))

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

def Header.signature (h : Header) (tokens : Array Token) (defaults : HeaderRoles) : SignatureTemplate :=
  {tokens,defaults,names := h.declaration.procedure.get!.frame.formals.map (·.name)}

def HeaderScope.define (s : HeaderScope) (name : Token) (sig : Array Token) (h : Header) :
    Except String HeaderScope := do
  if InputGroup.eligible sig then
    let inputs ← PublishedInputs.check h.inputs
    let own := s.defaults.groups.own.insert (none,publicKey name.text) inputs
    return {s with signatures := s.signatures.insert name.text {tokens := publicGroup name},
                   defaults.groups.own := own}
  let stored := h.signature sig s.defaults.toHeaderRoles
  return {s with signatures := s.signatures.insert name.text stored}

def signatureScope (s : HeaderScope) (path : String) (ts : Array Token)
    (typeName? : Option TypeLookup := none) : Except String HeaderScope := do
  if isDefaults ts then
    let (defaults,_) ← Pass.finish (signatureDefaults s.defaults) {path,tokens := ts,typeName?}
    return {s with defaults}
  let written ← InputGroup.expand path s.signatures s.defaults ts
  let tokens ← signatureHeader path written
  let h ← readSignature path tokens s.defaults typeName?
  let name := tokens[1]?.getD tokens.back!
  if s.signatures.contains name.text then
    failAt path ts[0]!.toSite "S_SIGNATURE" s!"duplicate signature '{name.text}'"
  HeaderScope.define s name (tokens.extract 2 (tokens.size-1)) h

def publishInputs (path : String) (tokens : Array Token) (defaults : PlaceTypes) (resolve : String → String)
    (typeName? : Option TypeLookup := none) : Except String PublishedInputs := do
  unless InputGroup.eligible (tokens.extract 2 (tokens.size-1)) do
    failAt path tokens[1]!.toSite "S_SIGNATURE" "expected a nonempty signature with inputs only"
  let h ← readSignature path tokens defaults typeName?
  PublishedInputs.check <| h.inputs.map fun p => if p.captured then p else {p with ty := resolve p.ty, captured := true}

def scopedSignature (s : HeaderScope) (path : String) (ts : Array Token)
    (typeName? : Option TypeLookup := none) : Except String HeaderScope := do
  unless ts[0]?.any (·.text == "pub") do return ← signatureScope s path ts typeName?
  let n := ts[2]!
  let key := n.toSite.token (publicKey n.text)
  let some sig := s.defaults.issuer?.bind (·.lookup? none key)
    | return ← signatureScope s path (ts.eraseIdx! 0) typeName?
  if s.signatures.contains n.text then failAt path n.toSite "S_SIGNATURE" s!"duplicate signature '{n.text}'"
  return {s with signatures := s.signatures.insert n.text sig}

def signature (path : String) (line : Nat) (text : String) (defaults : PlaceTypes) (table : Signatures) :
    Except String (String × Array Token) := do
  signatureTokens path (← lex path text line) defaults table

def qualify (tokens : Array Token) (index : Nat) (qualifier : String) : Array Token :=
  if !qualifier.isEmpty && index+1 < tokens.size then
    tokens.modify index (fun name => {name with text := qualifier ++ name.text})
  else tokens

def substitute (path : String) (tokens : Array Token) (signatures : Signatures) (defaults : PlaceTypes) (qualifier : String) :
    Except String (Array Token) := do
  let grouped ← InputGroup.expand path signatures defaults tokens
  let named ← expandNamed path signatures defaults grouped (argumentStart tokens)
  return qualify named (nameIndex tokens) qualifier

def decorate (prepared : Prepared) (h : Header) : Header :=
  let header := h.declaration.header
  let i := header.words.idxOf "proc" + 2 + (if h.declaration.procedure.get!.cold then 1 else 0)
  let header := if prepared.progress then
    {header with content := .text (header.words.take i ++ ["deadlock_free"] ++ header.words.drop i)}
    else header
  {h with declaration := {h.declaration with header,peer? := prepared.peer?,wordArithmetic := prepared.mode,arithmeticColumn := prepared.column}}

def asForeign (provider : Provider) (h : Header) : Header :=
  let vis := if h.declaration.isPrivate then ["private"] else []
  let words := vis ++ ["extern"] ++ provider.contract ++
    ["proc",h.declaration.procedure.get!.name,"="] ++ provider.target ++ h.declaration.words.drop 2
  {h with callbackTokens := provider.callbackTokens, declaration := {h.declaration with header := {h.declaration.header with content := .text words}}}

/-- Only an expression without a declared result or place default leaves
    its anonymous result untyped while the lexical interfaces are bound. -/
def Header.needsResultType (h : Header) := h.outputs.head?.any (·.ty.isEmpty)

def Header.withResultType (h : Header) (ty : String) : Header :=
  let frame := h.declaration.procedure.get!.frame
  let entry := frame.entry.map fun
    | .slot f => if f.name == anonymousResult then Source.Field.slot {f with type := some ty} else .slot f
    | field => field
  {h with outputs := [{name := anonymousResult,ty}], declaration := h.declaration.withFrame {frame with entry}}

def completeHeader (path : String) (tokens : Array Token) (p : Prepared) (h : Header) : Except String Header := do
  let some provider := p.provider | do
    if h.needsResultType && (!h.declaration.isPrivate || p.peer?.isSome) then
      failAt path tokens[0]!.toSite "S_SIGNATURE" "declare the result type with ):T or supply a default place type"
    return decorate p h
  if h.declaration.procedure.get!.cold || !h.expression.isEmpty || hasBodyMarker p.tokens then
    failAt path tokens[0]!.toSite "S_SIGNATURE" "foreign procedures take a signature and binding without a body or cold marker"
  return asForeign provider h

/-- Only the places supplied by the contract take its lexical roles.
    Added results and the procedure's locals keep their own scope. -/
def SignatureTemplate.bind (sig : SignatureTemplate) (defaults : PlaceTypes) :=
  let selected := sig.names.foldl (init := defaults) fun d name =>
    match sig.defaults.lookup name with
    | none => d
    | some ty =>
      let editInputs := if sig.defaults.editInputs.contains name then d.editInputs.insert name else d.editInputs.erase name
      let inputOpenings := match sig.defaults.inputOpenings[name]? with
        | some op => d.inputOpenings.insert name op
        | none => d.inputOpenings.erase name
      {d with named := d.named.insert name ty,editInputs,inputOpenings}
  {selected with groups.bound := sig.bound}

def headerDefaults (tokens : Array Token) (table : Signatures) (defaults : PlaceTypes) : PlaceTypes := Id.run do
  let i := argumentStart tokens
  unless tokens[i]?.any (·.text == ":") do return defaults
  let (site,_) := signatureAt tokens (i+1)
  return (signatureFor? table defaults site).elim defaults (·.bind defaults)

def parseTokens (path : String) (file : Option String) (input : Array Token)
    (signatures : Signatures := {}) (defaults : PlaceTypes := {}) (qualifier := "")
    (shared : Array Token := #[]) (typeName? : Option TypeLookup := none) : Except String Header := do
  let prepared ← prepareHeader path input
  let tokens := InputGroup.prepend shared (← substitute path prepared.tokens signatures defaults qualifier)
  let params := headerParams path tokens
  let defaults := defaults.bindParams params
  let roles := headerDefaults prepared.tokens signatures defaults
  let h := (← Pass.finish (parseHeader file roles (input[0]?.any (·.text == "pub"))) (headerCursor path tokens typeName? params)).1
  completeHeader path tokens prepared {h with headers := ⟨signatures,defaults⟩}

/-- The lexical type pass has already run for published inputs. -/
def Header.resolved (h : Header) : Option (Std.HashSet String) :=
  let groups := h.headers.defaults.groups
  if groups.own.isEmpty && groups.inherited?.isNone then none else
    h.inputs.foldl (fun seen p => if p.captured then some ((seen.getD {}).insert p.name) else seen) none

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
    (fn : Token) (worker : String) (params : Array Token) (typeName? : Option TypeLookup := none) :=
  let t := fn.toSite.token
  parseTokens path file (#[fn, t worker] ++ params ++ #[t "<eof>"]) scope.signatures scope.defaults (typeName? := typeName?)

def header (path : String) (file : Option String) (line : Nat) (text : String)
    (signatures : Signatures := {}) (defaults : PlaceTypes := {}) (qualifier := "") : Except String Header := do
  parseTokens path file (← lex path text line) signatures defaults qualifier

end Vive.Surface.Frame.Logical
