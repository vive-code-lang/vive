-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Header
import Vive.Source.Procedure
import Vive.Source.Signature.Labels
import Vive.Surface.Frame.Logical.Frames
import Vive.Surface.Frame.Logical.Provider

namespace Vive.Surface.Frame.Logical

def hasBodyMarker (ts : Array Token) := (bodyMarker? ts).isSome

abbrev Header.frame (h : Header) := h.declaration.procedure.get!.frame

/-- Read type and loan syntax before any consumer supplies free parameters. -/
def Header.typeError? (h : Header) (name ty : String) : Option String := do
  let names : TypeNames := h.headers.defaults.nominals
  let read := (Frontend.Header.annotation name ty).bind fun (head,_) => Core.TypeExpr.read (names.resolve head)
  let .error reason := read | none
  return reason

def Header.annotationError? (h : Header) : Option String :=
  let frame := h.frame
  let entry := frame.entry.findSome? fun field => do
    let .slot f := field | none
    h.typeError? f.name (← f.type)
  let masks := if frame.logical.isSome then [] else [frame.ok,frame.err]
  entry.or (masks.findSome? fun side => side.fields.findSome? fun w => do
    if Source.hasMarker w '%' || Source.hasMarker w '@' then none
    let (name,ty) ← Source.annotation? w
    h.typeError? name ty)

/-- The header parser consumes the sentinel for a declaration and stops
    at the body marker for an implementation. Defaults belong to the header. -/
def readSignature (path : String) (tokens : Array Token) (defaults : PlaceTypes)
    (typeName? : Option TypeLookup := none) : Except String Header := do
  let (h,c) ← Pass.finish (parseHeader none {defaults} id) {path,tokens,typeName?}
  unless c.pos == c.tokens.size do
    failAt path tokens[1]!.toSite "S_SIGNATURE" "signature cannot have a body"
  if let some why := h.annotationError? then failAt path tokens[1]!.toSite "S_TYPE" why
  return h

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

def selectSignature (path : String) (table : Signatures) (defaults : PlaceTypes) (name : Token) : Except String SignatureTemplate :=
  match signatureFor? table defaults name with
  | some sig => .ok sig
  | none => failAt path name.toSite "S_SIGNATURE" s!"unknown signature '{name.text}'"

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

/-- Keep an explicit quote so a fixed default with the same name cannot
    replace this literal when the API reader follows a signature. -/
@[inline] private def signatureRoot (raw : Token) :=
  let name := raw.operandName
  if name.text.front == '`' then {name with text := Source.labelName name.text, role := .spelling name.text} else name

private def appendMember (root field : Token) : Token :=
  {root with text := root.text ++ "." ++ Source.labelName field.operandName.text}

/-- Read a dotted signature name, retaining the root's site and counting its suffix tokens. -/
def signatureAt (tokens : Array Token) (i : Nat) : Token × Nat :=
  suffix (i+1) (signatureRoot tokens[i]!)
where
  suffix (j : Nat) (root : Token) : Token × Nat :=
    if h : j+1 < tokens.size ∧ tokens[j]!.text = "." then
      suffix (j+2) (appendMember root tokens[j+1])
    else (root,j-(i+1))
  termination_by tokens.size - j

def expandNamed (path : String) (table : Signatures) (defaults : PlaceTypes) (tokens : Array Token) (i : Nat) :
    Except String (Array Token × Option (SignatureTemplate × Nat)) := do
  unless tokens[i]?.any (fun t => t.lexical && t.text == ":") do return (tokens,none)
  let (site,suffix) := signatureAt tokens (i+1)
  let contract ← selectSignature path table defaults site
  let sig := contract.tokens
  if tokens[nameIndex tokens+1]?.any (·.text == "<") && sig[0]?.any (·.text == "<") then
    failAt path site.toSite "S_SIGNATURE" s!"signature '{site.text}' already supplies the procedure's type parameters"
  let tail := namedBody (tokens.extract (i+2+suffix) tokens.size)
  return (namedPrefix tokens i sig ++ tail,some (contract,tail.size))

namespace InputGroup

def expected := "expected a nonempty signature with inputs only. Declare bounds and exits on the consuming procedure."

def start (sig : Array Token) :=
  if sig[0]?.any (·.text == "<") then Direct.afterTypes sig 0 0 else 0

def binders (sig : Array Token) := sig.extract 0 (start sig)

def slots (sig : Array Token) :=
  let i := start sig
  if i == 0 then sig else sig.extract i sig.size

def eligible (sig : Array Token) : Bool :=
  let i := start sig
  sig.size > i+2 && sig[i]!.text == "(" && sig.back!.text == ")" &&
    afterInputs? sig i == some sig.size && !sig.any (·.text == ":") 0 i &&
    !(sig.any fun t => ["?", "%", "!", "->"].contains t.text)

/-- Capture the group's variables before a consuming binder can shadow nominal names. -/
def declared (h : Header) : List Parameter :=
  let params := h.headers.defaults.parameters
  if params.isEmpty then h.inputs else
    h.inputs.map fun p => {p with ty := TypeNames.markParameters params p.ty}

def contents (sig : Array Token) : Array Token :=
  let stop := if sig[sig.size-2]?.any (·.text == ",") then sig.size-2 else sig.size-1
  sig.extract 1 stop

/-- Only the synthetic opener moves to the caller. The next token
    still selects the defining signature. -/
def capturedAt (site : Site) (t : Token) :=
  if t.text == "<captured>" then site.token t.text else t

def openedAt (sig : Array Token) (site : Site) : Array Token :=
  (contents sig).modify 0 (capturedAt site)

/-- Append a flat or prefixed input group. Count the tokens consumed after `..`. -/
def splice (path : String) (table : Signatures) (defaults : PlaceTypes) (ts : Array Token)
    (i : Nat) (out : Array Token) : Except String (Nat × Array Token) := do
  let some first := ts[i+1]? | failAt path ts[i]!.toSite "S_SIGNATURE" "expected an input signature"
  let prefixed := ts[i+2]?.any (·.text == ":")
  unless ts[i]!.lexical && (!prefixed || ts[i+2]!.lexical) do
    failAt path ts[i]!.toSite "S_SYNTAX" "write the input group markers directly here"
  if prefixed && i+3 >= ts.size then
    failAt path first.toSite "S_SIGNATURE" "expected an input signature after the prefix"
  let skip := if prefixed then 3 else 1
  let (site,n) := signatureAt ts (i+skip)
  let count := skip+n
  unless ts[i+1+count]?.any (fun t => t.text == "," || t.text == ")") do
    failAt path site.toSite "S_SIGNATURE" "an input signature must occupy a whole group"
  let sig := (← selectSignature path table defaults site).tokens
  unless eligible sig do
    failAt path site.toSite "S_SIGNATURE" InputGroup.expected
  let sig := slots sig
  let joined := if prefixed then
      (out.push (ts[i]!.toSite.token "<inputs>")).push first ++ sig.modify 1 (capturedAt site.toSite)
    else out ++ openedAt sig site.toSite
  return (count,joined)

/-- Leave the closing parenthesis and expression forwarding intact. -/
def scan (path : String) (table : Signatures) (defaults : PlaceTypes) (ts : Array Token)
    (i depth : Nat) (start : Bool) (out : Array Token) : Except String (Array Token) :=
  if h : i < ts.size then
    let t := ts[i]
    if depth == 0 && t.text == ")" then .ok (out ++ ts.extract i ts.size)
    else if start && t.text == ".." then do
      let (n,next) ← splice path table defaults ts i out
      scan path table defaults ts (i+1+n) 0 false next
    else scan path table defaults ts (i+1) (Direct.nesting depth t.text) (depth == 0 && t.text == ",") (out.push t)
  else .ok out
termination_by ts.size - i

def expand (path : String) (table : Signatures) (defaults : PlaceTypes) (ts : Array Token) (i := argumentStart ts) :
    Except String (Array Token) := do
  let ts := signaturePlaces ts i
  unless ts[i]?.any (·.text == "(") && ts.any (·.text == "..") do return ts
  scan path table defaults ts (i+1) 0 true (ts.extract 0 (i+1))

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

/-- The role names introduced by the selected signature. A captured
    input group follows the signature's type binders. -/
def signatureRoles (scope : HeaderScope) (name : Token) : List String := Id.run do
  let some sig := signatureFor? scope.signatures scope.defaults name | return []
  let i := InputGroup.start sig.tokens + 1
  if sig.tokens[i]?.any (·.text == "<captured>") then
    if let some (.ok ps) := scope.defaults.groups.at? sig.tokens[i+1]! then
      return ps.val.map (fun p => p.inputPath.headD p.name) ++ sig.names
  return sig.names

/-- Expand the written signature once for local declarations, protocol
    inputs and the publication plan. Keep the original source sites. -/
def signatureHeader (s : HeaderScope) (path : String) (ts : Array Token) : Except String (Array Token) := do
  let tokens ← InputGroup.expand path s.signatures s.defaults ts
  let name := (tokens[1]?.getD tokens.back!).operandName
  unless Surface.validName name.text || (name.text.front == '`' && Identifier.valid name.unquoted.text true) do
    failAt path name.toSite "S_SIGNATURE" "expected a named procedure signature"
  return tokens

@[inline] def readNamed (s : HeaderScope) (path : String) (ts : Array Token) (typeName? : Option TypeLookup := none) :
    Except String (Array Token × Header) := do
  let tokens ← signatureHeader s path ts
  return (tokens,← readSignature path tokens s.defaults typeName?)

def Header.signature (h : Header) (tokens : Array Token) (defaults : HeaderRoles) : SignatureTemplate :=
  {tokens,defaults,names := h.frame.formals.map (·.name)}

def HeaderScope.define (s : HeaderScope) (name : Token) (sig : Array Token) (h : Header) :
    Except String HeaderScope := do
  if InputGroup.eligible sig then
    let inputs ← PublishedInputs.check (InputGroup.declared h)
    let own := s.defaults.groups.own.insert (none,publicKey name.text) inputs
    return {s with signatures := s.signatures.insert name.text {tokens := InputGroup.binders sig ++ publicGroup name},
                   defaults.groups.own := own}
  let stored := h.signature sig s.defaults.toHeaderRoles
  return {s with signatures := s.signatures.insert name.text stored}

def signatureScope (s : HeaderScope) (path : String) (ts : Array Token)
    (typeName? : Option TypeLookup := none) : Except String HeaderScope := do
  if isDefaults ts then
    let (defaults,_) ← Pass.finish (signatureDefaults s.defaults) {path,tokens := ts,typeName?}
    return {s with defaults}
  let (tokens,h) ← readNamed s path ts typeName?
  let name := (tokens[1]?.getD tokens.back!).operandName.unquoted
  if s.signatures.contains name.text then
    failAt path ts[0]!.toSite "S_SIGNATURE" s!"duplicate signature '{name.text}'"
  HeaderScope.define s name (tokens.extract 2 (tokens.size-1)) h

/-- Bind a group's layout selectors before another file imports it. -/
def captureOpening (types? : Option TypeLookup) (resolve : String → String) (b : PlaceBinding) : PlaceBinding :=
  let lookup? := types?.map deferred
  let bind := fun (name : String) (t : Token) =>
    let key := (lookup?.bind fun r => r t.toSite name).getD name
    {t with role := .signatureType (if key == name then resolve name else key)}
  let fields := List.map fun (t : Token) => bind t.text t
  let names : PlaceNames := match b.names with
    | .fields fs s => .fields (fs.map fun (raw,t) => (raw,bind raw t)) s
    | other => other
  {b with fields := fields b.fields, names, items := b.items.map fun (i,fs) => (i,fields fs)}

def publishInputs (path : String) (tokens : Array Token) (defaults : PlaceTypes) (resolve : String → String)
    (typeName? : Option TypeLookup := none) : Except String PublishedInputs := do
  unless InputGroup.eligible (tokens.extract 2 (tokens.size-1)) do
    failAt path tokens[1]!.toSite "S_SIGNATURE" InputGroup.expected
  let h ← readSignature path tokens defaults typeName?
  PublishedInputs.check <| (InputGroup.declared h).map fun p => if p.captured then p else
    {p with ty := resolve p.ty, captured := true, opening? := p.opening?.map (captureOpening typeName? resolve)}

def scopedSignature (s : HeaderScope) (path : String) (ts : Array Token)
    (typeName? : Option TypeLookup := none) : Except String HeaderScope := do
  unless ts[0]?.any (·.text == "pub") do return ← signatureScope s path ts typeName?
  let n := ts[2]!.operandName.unquoted
  let key := n.toSite.token (publicKey n.text)
  let some sig := s.defaults.issuer?.bind (·.lookup? none key)
    | return ← signatureScope s path (ts.eraseIdx! 0) typeName?
  if s.signatures.contains n.text then failAt path n.toSite "S_SIGNATURE" s!"duplicate signature '{n.text}'"
  return {s with signatures := s.signatures.insert n.text sig}

/-- Backticks protect one name. Keep malformed spellings for the name
    checker, including empty names and names starting with a digit. -/
@[inline] def namespaceStem (t : Token) : String :=
  if t.text.front == '`' then
    let name := t.unquoted.text
    if Identifier.valid name true then name else t.text
  else t.text

def qualify (tokens : Array Token) (index : Nat) (qualifier : String) : Array Token :=
  if !qualifier.isEmpty && index+1 < tokens.size then
    tokens.modify index (fun name => {name with text := qualifier ++ namespaceStem name})
  else tokens

def substitute (path : String) (tokens : Array Token) (signatures : Signatures) (defaults : PlaceTypes) (qualifier : String) :
    Except String (Array Token × Option (SignatureTemplate × Nat)) := do
  let i := argumentStart tokens
  let grouped ← InputGroup.expand path signatures defaults tokens i
  let (named,contract) ← expandNamed path signatures defaults grouped i
  return (qualify named (nameIndex tokens) qualifier,contract)

def decorate (prepared : Prepared) (h : Header) : Header :=
  let header := h.declaration.header
  let header := if prepared.progress then
    let i := header.words.idxOf "proc" + 2 + h.declaration.procedure.get!.cold.toNat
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
  let frame := h.frame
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

def bindRole (roles : HeaderRoles) (d : PlaceTypes) (name : String) : PlaceTypes :=
  (roles.lookup name).elim d fun ty =>
    let editInputs := if roles.editInputs.contains name then d.editInputs.insert name else d.editInputs.erase name
    let inputOpenings := match roles.inputOpenings[name]? with
      | some op => d.inputOpenings.insert name op
      | none => d.inputOpenings.erase name
    {d with named := d.named.insert name ty,editInputs,inputOpenings}

/-- Only the places supplied by the contract take its lexical roles.
    Added results and the procedure's locals keep their own scope. -/
def SignatureTemplate.bind (sig : SignatureTemplate) (defaults : PlaceTypes) :=
  let selected := sig.names.foldl (bindRole sig.defaults) defaults
  {selected with groups.bound := sig.bound}

/-- Interface inputs and an added exit belong to the consumer. A signature
    with its own binder already scopes the annotations it supplies. -/
def borrowedTypes? (tokens : Array Token) (shared : Nat)
    (contract : Option (SignatureTemplate × Nat)) : Option Surface.SignatureTypes := do
  let (sig,tail) ← contract
  let inherited := sig.tokens[0]?.any (·.text == "<")
  let first := if shared == 0 then 0 else argumentStart tokens + 1 + shared
  return {first,stop := tokens.size-tail,names := {},inherited}

/-- A named procedure can append its own exits to the issuer's entry.
    Only the issuer's own exits and loans refer to its private slots. -/
def SignatureTemplate.bindSlots (sig : SignatureTemplate) (members : Std.HashMap String String)
    (extraInputs extraExits : Bool) (frame : Source.Signature) :=
  let name := fun n =>
    let label := SourceSlots.operandLabel n
    (members[label]?).elim n (Frontend.Layouts.hiddenName · label)
  let ty := fun t => mapAnchors t name
  let slot := if extraExits then id else Source.relabelField name
  let skip := if !extraInputs then none else
    some (Std.HashSet.ofList ((frame.formals.map (·.name)).filter (!sig.names.contains ·)))
  TypeNames.mapFrame frame ty slot skip

def Header.importSlots (h : Header) (file : Option String) (extraInputs : Bool)
    (tokens : Array Token) (contract : Option (SignatureTemplate × Nat)) :=
  let foreign? := contract.bind fun (sig,tail) => do
    let (owner,members) ← sig.privateSlots?
    guard (file.any (· != owner))
    return (sig,tail,members)
  match foreign? with
  | none => h
  | some (sig,tail,members) =>
    let extraExits := tokens[tokens.size-tail]?.any (fun (t : Token) => t.text == "ok")
    {h with declaration := h.declaration.withFrame (sig.bindSlots members extraInputs extraExits h.frame)}

def parseTokens (path : String) (file : Option String) (input : Array Token)
    (signatures : Signatures := {}) (defaults : PlaceTypes := {}) (qualifier := "")
    (shared : Array Token := #[]) (typeName? : Option TypeLookup := none) : Except String Header := do
  let prepared ← prepareHeader path input
  let (tokens,contract) ← substitute path prepared.tokens signatures defaults qualifier
  let tokens := InputGroup.prepend shared tokens
  let roles := contract.elim id (·.1.bind)
  let reader := parseHeader file {signatures,defaults} roles (input[0]?.any (·.text == "pub"))
  let signatureTypes? := borrowedTypes? tokens shared.size contract
  let h := (← Pass.finish reader {path,tokens,typeName?,signatureTypes?}).1
  completeHeader path tokens prepared (h.importSlots file (!shared.isEmpty) tokens contract)

/-- The lexical type pass has already run for published inputs. -/
def Header.resolved (h : Header) : Option (Std.HashSet String) :=
  let groups := h.headers.defaults.groups
  if groups.own.isEmpty && groups.inherited?.isNone then none else
    h.inputs.foldl (fun seen p => if p.captured then some ((seen.getD {}).insert p.name) else seen) none

/-- Exclude roots shadowed by a local formal or another group. -/
def Header.visibleInputs (h : Header) (outer : Source.InputGroups) : Source.InputGroups := Id.run do
  let inner := h.inputGroups
  if outer.widths.isEmpty then return inner
  let formals := h.frame.formals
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

/-- A nested declaration can borrow a generic header if the enclosing
    declaration supplies all of its type parameters and constraints. -/
def Header.suppliedBy (h : Header) (outer : Core.ProcedureName) :=
  (Core.declaredProc h.declaration.procedure.get!.name).toOption.any fun required =>
    required.params.all outer.params.contains && required.bounds.all outer.bounds.contains

def Header.renamed (h : Header) (name : String) :=
  {h with declaration.procedure := some {h.declaration.procedure.get! with name}}

def localHeader (path : String) (file : Option String) (scope : HeaderScope)
    (fn : Token) (worker : String) (params : Array Token) (typeName? : Option TypeLookup := none) : Except String Header := do
  let t := fn.toSite.token
  let tokens := #[fn, t (Source.Targets.name worker)] ++ params ++ #[t "<eof>"]
  let h ← parseTokens path file tokens scope.signatures scope.defaults (typeName? := typeName?)
  if !h.binders.isEmpty then
    unless h.suppliedBy (← Core.declaredProc worker) do
      failAt path fn.toSite "S_SIGNATURE" "declare the closure's type parameters and bounds on the enclosing procedure"
  return h.renamed worker

def header (path : String) (file : Option String) (line : Nat) (text : String)
    (signatures : Signatures := {}) (defaults : PlaceTypes := {}) (qualifier := "") : Except String Header := do
  parseTokens path file (← lex path text line) signatures defaults qualifier

end Vive.Surface.Frame.Logical
