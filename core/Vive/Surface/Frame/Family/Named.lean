-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Template
import Vive.Surface.Frame.Family.Private
import Vive.Surface.Frame.Family.Header
import Vive.Surface.Frame.Family.Block
import Vive.Surface.Frame.TypePolicy
import Vive.Surface.Frame.Substitution
import Vive.Surface.Frame.Range
import Vive.Source.AssemblyText

/-! A family or fragment has an ordered, possibly empty parameter
    list. Its use selects the definition in scope and reads one
    argument per parameter. -/
namespace Vive.Surface.Frame

/-- Look up a selector in the enclosing row before introducing the next row’s binders. -/
def Family.Scope.inRows (codes : Codes) (env : Substitution.Bindings) : Family.Scope :=
  {codes, collection := fun k => env.getD k k}

inductive TemplateInput where
  | text
  | capture (type? : Option {s : String // validName s})
  | fallback (text : String)
  deriving Inhabited

def TemplateInput.annotated? (name : String) : Option TemplateInput :=
  if h : validName name then some (.capture (if name == "expr" then none else some ⟨name,h⟩))
  else none

def TemplateInput.captured (input : TemplateInput) := input matches .capture _

structure TemplateFormal where
  key : String
  input : TemplateInput
  deriving Inhabited

/-- A local keeps its authored key, including braces for explicit interpolation. -/
def FragmentLocal := String

structure DeclarationFamily where
  parameters : Array TemplateFormal
  body : Array String
  file : String
  firstLine : Nat
  indent : Nat
  statements : Bool
  arithmetic : Source.ArithmeticMode
  literal : Source.AssemblyText.Literals body := ⟨_,rfl⟩
  locals? : Option (Array FragmentLocal) := none
  assembly : Bool := false
  modeUse? : Option (Nat × String) := none
  /-- A public signature carries the inputs resolved in its declaring scope. -/
  inputs? : Option PublishedInputs := none
  /-- An expansion can publish a declaration authored in a separate file. -/
  sourceSite? : Option (String × Nat) := none

def DeclarationFamily.declarationSite (d : DeclarationFamily) : String × Nat × Nat :=
  let (path,column) := d.sourceSite?.getD (d.file,1)
  (path,d.firstLine-1,column)

def DeclarationFamily.names (f : DeclarationFamily) := f.parameters.map (·.key)

abbrev DeclarationFamilies := Std.HashMap String DeclarationFamily

abbrev StatementRule := String → String → Bool

structure PublishedTemplates where
  rule? : Option StatementRule := none
  candidates : Thunk (Std.HashMap String (List DeclarationFamily)) := Thunk.pure {}
  visible : String → Bool := fun _ => false
  definitionMode? : DeclarationFamily → Option Source.ArithmeticMode := fun _ => none

instance : Inhabited PublishedTemplates := ⟨{}⟩

def PublishedTemplates.providers (s : PublishedTemplates) (name : String) :=
  (s.candidates.get.getD name []).filter (s.visible ·.file)

/-- An explicit family binding wins over an inherited name. Public imports
    contribute the original definitions, coalesced by provider file. -/
structure TemplateScope where
  direct : DeclarationFamilies := {}
  published : PublishedTemplates := {}
  deriving Inhabited

instance : Coe DeclarationFamilies TemplateScope := ⟨fun direct => {direct}⟩

def TemplateScope.withRule (s : TemplateScope) (rule : Option StatementRule) :=
  {s with published := {s.published with rule? := rule}}

def TemplateScope.extend (s : TemplateScope) (defs : DeclarationFamilies) :=
  {s with direct := s.direct.union defs}

def PublishedTemplates.lookup? (s : PublishedTemplates) (name : String) : Option DeclarationFamily :=
  match s.providers name with
  | [d] => some d
  | _ => none

def TemplateScope.lookup? (s : TemplateScope) (name : String) : Option DeclarationFamily :=
  s.direct[name]? <|> s.published.lookup? name

def TemplateScope.unknown (s : TemplateScope) (name : String) : String :=
  match s.published.providers name with
  | a :: b :: _ => s!"ambiguous declaration family '{name}' from '{a.file}' and '{b.file}'"
  | _ => s!"unknown declaration family '{name}'"

namespace DeclarationFamily

def readLine (p : Parse α) (path line : String) (number : Nat) : Except String α := do
  let tokens ← lexFrame path line number
  let (value,next) ← Pass.finish p {path,tokens}
  if next.pos+1 == tokens.size then return value
  let found := tokens[next.pos]!
  failAt path found.toSite "S_SYNTAX" s!"expected <eof>, found {found.text}"

def moreParameters : Parse Bool := do
  let next := (← peek).text
  return next != "local" && next != "<eof>"

def annotation (statements : Bool) : Parse Bool :=
  if statements then accept ":" else pure false

def input (marked : Bool) : Parse TemplateInput := do
  if !marked then return .text
  let t ← take
  let some item := TemplateInput.annotated? t.text | syntaxError t "expected expr or a type name"
  return item

structure Capture where
  formal : String
  start : Nat
  stop : Nat
  supplied? : Option (String × LocalMarks) := none
  type? : Option {s : String // validName s} := none

abbrev BookSource := Thunk (Except String Codes)

structure Use where
  name : String
  family : DeclarationFamily
  bindings : Substitution.Bindings
  keys : LocalKeys := {}
  values : Array Capture := #[]
  books : BookSource := Thunk.pure (.ok {})
  after? : Option Source.ArithmeticMode := none
  omitted : List (String × String) := []
  scope : TemplateScope := {}
  privateRoots : PrivateRoots := .pure {}

/-- Read a literal table as one template argument. The static loop
    consuming it checks the shape of the rows against its binders. -/
def grouped (left right : String) (item : Parse String) (bare := false) : Parse String := do
  if ← accept left then
    if left == "[" && (← peek).text == right then
      expect right
      return left ++ right
    let xs ← Family.series item (accept ",")
    expect right
    return left ++ String.intercalate "," xs.toList ++ right
  Family.value bare

/-- Keep the cells of a compact row apart until the consuming static
    header determines the number of columns. -/
def moreCells : Parse Bool := do
  let next := (← peek).text
  return next != "," && next != "]" && next != "<eof>"

def argumentRow : Parse String := do
  if (← peek).text == "(" then return ← grouped "(" ")" Family.rowValue
  let xs ← Family.series Family.rowValue moreCells
  return " ".intercalate xs.toList

/-- Numbers between holes must be integer tokens, even when a floating
    exponent would consist entirely of name characters. -/
def namePiece (t : Token) : Bool :=
  if t.text.front.isDigit then
    let hex := t.text.startsWith "0x"
    (number.readDigits t.text hex (if hex then 2 else 0) 0 true).isSome
  else !t.text.isEmpty

def namePart? (ts : Array Token) (i : Nat) : Option (Nat × String) :=
  if i < ts.size then
    let (j,t) := Template.entry ts i
    let valid := if j == i+1 then Identifier.valid t.text else ts.all namePiece i j
    if valid then some (j,t.text) else none
  else none

/-- A fragment can forward a name that its enclosing static loop will
    finish expanding. Keep the token boundaries for marked local names. -/
def composed? (ts : Array Token) (i : Nat) : Option (Nat × String) := do
  guard (ts[i]?.any (·.text == "{") || ts[i+1]?.any fun t => t.text == "{" || t.text == ":")
  let (j,head) ← namePart? ts i
  if ts[j]?.any (·.text == ":") && ts[j+1]?.any (·.text == ":") then
    let (k,member) ← namePart? ts (j+2)
    return (k,head ++ "::" ++ member)
  guard (i+1 < j)
  return (j,head)

def argument (bare := false) : Parse String := do
  let s ← get
  if let some (stop,name) := composed? s.tokens s.pos then
    set {s with pos := stop}
    return name
  grouped "[" "]" argumentRow bare

/-- Mark tokens in the resulting value, including the spaces retained
    between cells of a compact table row. -/
def marks (row : RowOrigin) (start stop : Cursor) (value : String) : LocalMarks := Id.run do
  let mut rest := value.toSubstring
  let mut offset := 0
  let mut out := []
  for t in start.tokens[start.pos:stop.pos] do
    if rest.front == ' ' then
      rest := rest.drop 1
      offset := offset+1
    let size := t.text.length
    if let some mark := row.privateMark? t.column t.text then out := (offset,mark) :: out
    offset := offset+size
    rest := rest.drop size
  return out

def partner? : String → Option String
  | "(" => some ")"
  | "[" => some "]"
  | "{" => some "}"
  | _ => none

def lastPart (t : String) := ["<eof>",";",")","]","}"].contains t

def atToken (ts : Array Token) (i : Nat) := ts[i]?.getD ts.back!

/-- Preserve caller syntax until the procedure's places, static names
    and positional groups are in scope. A bare nonfinal input is one
    attached group. Commas in a specialized call belong to the callee. -/
def valueEnd (ts : Array Token) (bare outer : Bool) (start i angle : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 =>
    let t := atToken ts i
    if lastPart t.text || (outer && i ≥ angle && (t.text == "," ||
        (bare && i > start && t.column > ts[i-1]!.endColumn))) then some i
    else match partner? t.text with
      | some close => do
        let j ← valueEnd ts false false start (i+1) 0 fuel
        guard ((atToken ts j).text == close)
        valueEnd ts bare outer start (j+1) angle fuel
      | none =>
        let end_ := if i ≥ angle && t.text == "<" then (Parser.angleEnd ts (i+1) 1).getD 0 else angle
        valueEnd ts bare outer start (i+1) end_ fuel

def endAt (bare : Bool) (s : Cursor) :=
  (valueEnd s.tokens bare true s.pos s.pos 0 s.tokens.size).getD s.pos

def valueSpan (bare : Bool) : Parse Unit := do
  let s ← get
  let i := endAt bare s
  if i == s.pos then syntaxError (← peek) "expected a fragment input"
  set {s with pos := i}

structure Operand where
  key : String
  text : String
  begin_ : Cursor
  last : Cursor
  input : TemplateInput
  supplied? : Option LocalMarks := none

def Operand.capture? (x : Operand) : Option Capture :=
  if let .capture ty := x.input then
    let ts := x.begin_.tokens
    let last := ts[x.last.pos-1]!
    some ⟨x.key,ts[x.begin_.pos]!.column-1,last.endColumn - 1,
      x.supplied?.map (x.text,·),ty⟩
  else none

/-- Keep each token and its adjacency. A single separating space also
    preserves the offsets used by the private-name mark reader. -/
def tokenText (s : Cursor) (stop : Nat) :=
  String.intercalate "" ((List.range' s.pos (stop-s.pos)).map fun i =>
    let t := atToken s.tokens i
    if i > s.pos && t.column > s.tokens[i-1]!.endColumn then " " ++ t.text else t.text)

/-- Parentheses carry syntax through substitution, including its grouping. -/
def textual (bare := false) : Parse String := do
  let s ← get
  unless ← accept "(" do return ← argument bare
  let _ ← Family.series (valueSpan false) (accept ",")
  expect ")"
  return tokenText s (← get).pos

/-- Both kinds of template can default text. Only fragments capture runtime values. -/
def formalInput (statements : Bool) : Parse TemplateInput := do
  if ← accept "=" then return .fallback (← textual true)
  if statements then input (← annotation statements) else return .text

def formal (statements : Bool) : Parse TemplateFormal := do
  let key ← Family.parameter false
  let kind ← formalInput statements
  return ⟨key,kind⟩

def moreFormals (paren : Bool) : Parse Bool :=
  if paren then accept "," else moreParameters

def optional (f : TemplateFormal) := f.input matches .fallback _

def trailing (fields : List TemplateFormal) :=
  (fields.dropWhile fun f => !optional f).all optional

def listFormals (statements paren : Bool) : Parse (Array TemplateFormal) := do
  let fields ← Family.series (formal statements) (moreFormals paren)
  if paren then expect ")"
  unless Vive.allDistinct (fields.toList.map (fun x => Family.unbraced x.key)) do
    syntaxError (← peek) "duplicate family parameter"
  unless trailing fields.toList do
    syntaxError (← peek) "required family parameters must precede defaults"
  return fields

def formals (statements : Bool) : Parse (Array TemplateFormal) := do
  if ← accept "(" then
    if ← accept ")" then return #[]
    listFormals statements true
  else
    unless ← moreParameters do return #[]
    listFormals statements false

def header (statements : Bool) : Parse (Token × Array TemplateFormal) := do
  expect (if statements then "fragment" else "family")
  return (← identifier,← formals statements)

def localName : Parse String := do
  if ← accept ".." then return ".."
  Family.parameter false

def moreLocals : Parse Bool := do
  if (← peek).text == "<eof>" then return false
  discard (accept ",")
  return true

def definition (statements : Bool) : Parse (Token × Array TemplateFormal × Option (Array String)) := do
  let (name,args) ← header statements
  if !statements then return (name,args,none)
  unless ← accept "local" do return (name,args,none)
  let keys ← Family.series localName moreLocals
  unless Vive.allDistinct (args.toList.map (fun x => Family.unbraced x.key) ++ keys.toList.map Family.unbraced) do
    syntaxError name "duplicate fragment name"
  return (name,args,some keys)

def spelling (capture bare : Bool) : Parse String :=
  if capture then do
    valueSpan bare
    return ""
  else textual bare

def operand (f : TemplateFormal) (bare : Bool) : Parse Operand := do
  let start ← get
  let text ← spelling f.input.captured (bare || f.key == "..")
  return ⟨f.key,text,start,← get,f.input,none⟩

def actuals (paren sep : Bool) : List TemplateFormal → Parse (List Operand)
  | [] => pure []
  | f::rest => do
    if sep then expect ","
    let value ← operand f (!paren && !rest.isEmpty)
    return value :: (← actuals paren paren rest)

/-- A nested call, an index or a range *inside* a captured expression
    belongs to that argument. Ask the regular reader about its extent. -/
def marker (paren : Bool) (s : Cursor) :=
  (atToken s.tokens s.pos).text == ".." && endAt (!paren) s == s.pos + 1

/-- One pass over the explicit tail fixes its arity. Commas delimit
    parenthesized operands. In the bare form one attached group,
    including balanced delimiters, occupies one position. -/
def suffix (paren : Bool) (s : Cursor) : Nat → List Bool
  | 0 => []
  | fuel+1 =>
    let pos := if paren && (atToken s.tokens s.pos).text == "," then s.pos+1 else s.pos
    let stop := endAt (!paren) {s with pos}
    if stop == pos then [] else
    let gap := stop == pos+1 && (atToken s.tokens pos).text == ".."
    gap :: suffix paren {s with pos:=stop} fuel

def slots (paren : Bool) (s : Cursor) (fields : List TemplateFormal) : List Bool :=
  if marker paren s then
    true :: suffix paren {s with pos:=s.pos+1} s.tokens.size
  else
    match fields with
    | [] => []
    | f :: rest =>
      match Pass.finish (operand f (!paren)) s with
      | .error _ => []
      | .ok (_,t) =>
        let pos := if paren && (atToken t.tokens t.pos).text == "," then t.pos+1 else t.pos
        false :: slots paren {t with pos} rest

/-- Look up the same name and private marks as an explicit interpolation. -/
def binding (origin : Option RowOrigin) (formal : String) : String × LocalMarks :=
  let env := (origin.map (·.caller)).getD {}
  let key := if env.contains formal then formal else Family.unbraced formal
  let text := env.getD key formal
  let entry := (origin.bind (·.fragment)).bind (·.keys[key]?)
  (text,(entry.map (·.marks)).getD [])

def Operand.site (x : Operand) := atToken x.begin_.tokens x.begin_.pos

/-- Read the substituted argument in the same grammar as an explicit
    cell. Its authored extent is the marker, including for a capture. -/
def supply (origin : Option RowOrigin) (gap : Operand) (f : TemplateFormal) : Option Operand := do
  let (raw,roles) := binding origin f.key
  let text ← (readLine textual gap.begin_.path raw gap.site.line).toOption
  return {gap with key := f.key, text, input := f.input, supplied? := some roles}

def provided (fields : List TemplateFormal) (i n : Nat) :=
  fields.take i ++ [⟨"..",.capture none⟩] ++ fields.drop (i+n)

def fill (origin : Option RowOrigin) (args : List Operand) (i : Nat) (omitted : List TemplateFormal) : Option (List Operand) := do
  let gap ← args[i]?
  guard (gap.site.text == ".." && gap.last.pos == gap.begin_.pos + 1)
  let middle ← omitted.mapM (supply origin gap)
  return args.take i ++ middle ++ args.drop (i+1)

def readRange (origin : Option RowOrigin) (paren : Bool) (fields omitted : List TemplateFormal)
    (i : Nat) : Parse (List Operand) := do
  let args ← actuals paren false (provided fields i omitted.length)
  let some result := fill origin args i omitted | syntaxError (← peek) "expected '..' as a complete template argument"
  return result

def layout (paren : Bool) (s : Cursor) (fields : List TemplateFormal) (policy := false) :=
  if s.tokens.any (·.text == "..") s.pos then
    let args := slots paren s fields
    let tail := if policy && !paren then Logical.policyWidth s.tokens else 0
    alignArguments (args.take (args.length - tail)) fields id
  else ArgumentRange.direct

/-- Fill the omitted suffix in declaration order. Earlier operands are already
    bound. The resulting text is checked wherever the family uses it. -/
def fillDefaults (s : Cursor) (env : Substitution.Bindings) : List TemplateFormal → Option (List Operand)
  | [] => some []
  | f::fs => do
    let .fallback src := f.input | none
    let value := Substitution.text src env
    -- Imported declarations also supply defaults. Keep the expansion on one row.
    guard (!value.contains '\n')
    let rest ← fillDefaults s (env.insert f.key value) fs
    return ⟨f.key,value,s,s,f.input,none⟩ :: rest

def explicitCount (paren policy : Bool) (s : Cursor) :=
  let tail := if policy && !paren then Logical.policyWidth s.tokens else 0
  (suffix paren s s.tokens.size).length - tail

def positional (paren policy : Bool) (fields : List TemplateFormal) : Parse (List Operand) := do
  unless fields.any optional do return ← actuals paren false fields
  let n := explicitCount paren policy (← get)
  if n ≥ fields.length then return ← actuals paren false fields
  let args ← actuals paren false (fields.take n)
  let env := Std.HashMap.ofList (args.map fun x => (x.key,x.text))
  let some rest := fillDefaults (← get) env (fields.drop n)
    | syntaxError (← peek) "expected a family argument or a single-line default"
  return args ++ rest

def arguments (origin : Option RowOrigin) (paren : Bool) (fields : List TemplateFormal) (policy := false) : Parse (List Operand) := do
  match layout paren (← get) fields policy with
  | .direct => positional paren policy fields
  | .invalid => syntaxError (← peek) "expected one forwarded argument range within the declared parameters"
  | .gap before _ omitted _ => readRange origin paren fields omitted before.length

def operands (params : Array TemplateFormal) (origin : Option RowOrigin := none) (policy := false) : Parse (List Operand) := do
  let paren ← accept "("
  let args ← arguments origin paren params.toList policy
  if paren then expect ")"
  return args

def forwarded (origin : Option RowOrigin) (values : List Operand) : LocalKeys :=
  if let some row := origin.filter (·.fragment.isSome) then
    values.foldl (fun (keys : LocalKeys) x =>
      if x.input.captured then keys else
      let roles := x.supplied?.getD (marks row x.begin_ x.last x.text)
      if roles.isEmpty then keys else keys.insert x.key {marks:=roles}) {}
  else {}

def bound (name : String) (family : DeclarationFamily) (args : List Operand) (origin : Option RowOrigin)
    (after? : Option Source.ArithmeticMode := none) (scope : TemplateScope := {}) : Use :=
  let keys := forwarded origin args
  let values := (args.filterMap Operand.capture?).toArray
  -- A capture gets its name when this invocation enters the caller's scope.
  let omitted := if keys.isEmpty && values.isEmpty then [] else args.filterMap fun x =>
    if let .fallback src := x.input then
      if x.begin_.pos == x.last.pos then some (x.key,src) else none
    else none
  ⟨name,family,Std.HashMap.ofList (family.names.toList.zip (args.map (·.text))),
    keys, values, Thunk.pure (.ok {}),after?,omitted,scope,.pure {}⟩

def callHead (statements : Bool) : Parse Bool := do
  if !statements && (← peek).text == "defaults" then
    expect "defaults"
    expect ".."
    return true
  if !statements || (← peek).text == "expand" then
    expect (if statements then "expand" else "instantiate")
  return false

/-- A declaration header can offer an arithmetic default on its first content row. -/
def declaredMode? (family : DeclarationFamily) (args : List Operand) : Option Source.ArithmeticMode := do
  let first ← family.body.find? FamilyBody.content
  let row := first.trim
  if !FamilyDirective.starts row.toSubstring "defaults" then none else
  let bindings := Substitution.environment family.names (args.map (·.text)).toArray
  (Logical.defaultsPolicy (Substitution.text row bindings)).toOption

def callMode (policy : Bool) (family : DeclarationFamily) (args : List Operand) :
    Parse (Option Source.ArithmeticMode) := do
  if !policy then return none
  let next ← peek
  if next.text == "<eof>" then
    let some mode := declaredMode? family args | syntaxError next "expected a mode or a family with leading defaults"
    return some mode
  return some (← Logical.arithmeticPolicy)

def call (families : TemplateScope) (statements : Bool) (origin : Option RowOrigin := none) : Parse Use := do
  let policy ← callHead statements
  let name ← identifier
  let some family := families.lookup? name.text | syntaxError name (families.unknown name.text)
  if family.statements != statements then syntaxError name "template used in the wrong context"
  let args ← operands family.parameters origin policy
  return bound name.text family args origin (← callMode policy family args) families

def application (path line : String) (number : Nat) (families : TemplateScope) (statements := false) :=
  readLine (call families statements) path line number

/-- Read the header in its definition's scope, after all family names are known. -/
def definitionMode? (family : DeclarationFamily) (scope : TemplateScope) : Option Source.ArithmeticMode := do
  let (number,row) ← family.modeUse?
  let use ← (application family.file row number scope).toOption
  use.after?

def initialMode (family : DeclarationFamily) (scope : TemplateScope) : Source.ArithmeticMode :=
  if family.modeUse?.isNone then family.arithmetic else
    (scope.published.definitionMode? family <|> family.definitionMode? scope).getD family.arithmetic

def Use.initialMode (u : Use) := u.family.initialMode u.scope

def invoke (path : String) (r : ExpandedRow) (fs : TemplateScope) (statements := true) :=
  let origin := if r.origin.fragment.isSome || !r.origin.caller.isEmpty then some r.origin else none
  readLine (call fs statements origin) path r.text r.origin.number

/-- Root positions are physical ordinals after declarations expand.
    Nested positions belong to their provider's ordered body. -/
structure Active where
  veto : Std.HashSet (List Nat) := {}
  site? : Option (ExpandedRow → Option (String → Bool)) := none
  root : Nat
  parents : List (String × Nat) := []
  privateRoots : PrivateRoots := .pure {}

def Active.address (a : Active) (line : Nat) := line :: a.root :: a.parents.map Prod.snd

def Use.privateKeys (u : Use) :=
  let locals : Array String := u.family.locals?.getD #[]
  locals ++ u.values.map (·.formal)

def Use.scoped (u : Use) (first : Nat) (active : Active) : Use :=
  let names := u.privateKeys
  if names.isEmpty then {u with privateRoots := active.privateRoots} else
    let address := (active.address first).map toString
    let stem := privateStem ++ String.intercalate "_" address ++ "_"
    let locals := (u.family.locals?.getD #[]).size
    let (bindings,keys) := names.toList.zipIdx.foldl (fun (bindings,keys) (key,i) =>
      let value := stem ++ toString i
      let entry := { marks := [(0,{width:=value.length})], declared := i < locals : LocalKey }
      (bindings.insert key value, keys.insert key entry)) (u.bindings,u.keys)
    let parent := active.privateRoots
    let privateRoots := Thunk.mk fun _ =>
      names.foldl (fun roots key => roots.insert (privateSymbol bindings[key]!)) parent.get
    {u with bindings,keys,privateRoots}

/-- Expand a default under the preceding parameters' final bindings, retaining
    the same private-name marks as an explicitly forwarded operand. -/
def markedDefault (src : String) (env : Substitution.Bindings) (keys : LocalKeys) :=
  let row := Substitution.scan src env 0 0 ⟨"",{number := 0, fragment := some {source:=src,keys}}⟩
  let ts := (lexFrame "" row.text 0).toOption.getD #[]
  let roles := ts.toList.filterMap fun t =>
    (row.origin.privateMark? t.column t.text).map fun mark => (t.column-1,mark)
  (row.text,roles)

def scopedArguments (u : Use) : Substitution.Bindings × LocalKeys := Id.run do
  if u.omitted.isEmpty then return (u.bindings,u.keys)
  let mut env := u.bindings
  for name in u.family.locals?.getD #[] do env := env.erase name
  for (name,_) in u.omitted do env := env.erase name
  let mut bindings := u.bindings
  let mut keys := u.keys
  for (name,src) in u.omitted do
    let (value,roles) := markedDefault src env keys
    env := env.insert name value
    bindings := bindings.insert name value
    if !roles.isEmpty then keys := keys.insert name {marks:=roles}
  return (bindings,keys)

def Use.completed (u : Use) : Use :=
  let args := scopedArguments u
  {u with bindings := args.1, keys := args.2}

end DeclarationFamily
end Vive.Surface.Frame
