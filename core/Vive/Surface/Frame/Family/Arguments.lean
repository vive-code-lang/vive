-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Cells
import Vive.Surface.Frame.Family.Declarations
import Vive.Surface.Frame.Range
import Vive.Surface.Frame.Substitution
import Vive.Surface.Frame.TypePolicy

/-! Read template parameters and arguments. Both declarations and calls
    preserve text, capture sites and the extent of a forwarded range. -/
namespace Vive.Surface.Frame.DeclarationFamily

def moreParameters : Parse Bool := do
  let next := (← peek).text
  return next != "local" && next != "<eof>"

def tokenOrigin (key : LocalKey) (row : RowOrigin) (token : Token) (offset : Nat) : LocalKey := Id.run do
  if let some mark := row.privateMark? token.column token.text then
    return {key with marks := (offset,mark) :: key.marks}
  if let some file := row.module? token.column then
    return {key with modules := (offset,file) :: key.modules}
  return key

/-- Spaces between tokens contract to one character in tokenText. -/
def marks (row : RowOrigin) (start stop : Cursor) (value : String) : LocalKey := Id.run do
  let mut rest := value.toSubstring
  let mut offset := 0
  let mut out : LocalKey := {}
  for t in start.tokens[start.pos:stop.pos] do
    if rest.front == ' ' then
      rest := rest.drop 1
      offset := offset+1
    out := tokenOrigin out row t offset
    offset := offset+t.text.length
    rest := rest.drop t.text.length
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

structure Operand extends TemplateFormal where
  text : String
  begin_ : Cursor
  last : Cursor
  supplied? : Option LocalKey := none

def Operand.capture? (x : Operand) : Option Capture :=
  if let .capture binding := x.input then
    let ts := x.begin_.tokens
    let start := (atToken ts x.begin_.pos).column-1
    let stop := if x.last.pos == x.begin_.pos then start else ts[x.last.pos-1]!.endColumn-1
    some ⟨x.key,start,stop,x.supplied?.map (x.text,·),binding⟩
  else none

/-- Keep each token and its adjacency. A single separating space also
    preserves the offsets used by the private-name mark reader. -/
def tokenText (s : Cursor) (stop : Nat) :=
  String.intercalate "" ((List.range' s.pos (stop-s.pos)).map fun i =>
    let t := atToken s.tokens i
    if i > s.pos && t.column > s.tokens[i-1]!.endColumn then " " ++ t.text else t.text)

/-- Parentheses carry syntax through substitution, including its grouping. -/
def textual : Parse String := do
  let s ← get
  if ← accept "(" then
    let _ ← Family.series (valueSpan false) (accept ",")
    expect ")"
  else valueSpan true
  return tokenText s (← get).pos

def mode? : String → Option TemplateInput
  | "syntax" => some .text
  | "place" => some (.capture .place)
  | "static" => some (.capture .constant)
  | _ => none

def mode (runtime : Bool) : Parse (Option TemplateInput) := do
  if !runtime then return some .text
  let chosen := mode? (← peek).text
  if chosen.isSome then discard take
  return chosen

/-- Only the ordinary runtime binder takes a type annotation. -/
def formalInput (chosen : Option TemplateInput) : Parse TemplateInput := do
  if let some input := chosen then return input
  unless ← accept ":" do return .capture (.value none)
  let t ← take
  if h : validName t.text then return .capture (.value (some ⟨t.text,h⟩))
  syntaxError t "expected a fragment input type"

def fallback : Parse (Option String) := do
  if ← accept "=" then return some (← textual)
  return none

def formal (runtime : Bool) : Parse TemplateFormal := do
  let chosen ← mode runtime
  let key ← Family.parameter false
  return ⟨key,← formalInput chosen,← fallback⟩

def moreFormals (paren : Bool) : Parse Bool :=
  if paren then accept "," else moreParameters

def optional (f : TemplateFormal) := f.default?.isSome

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

def header (statements : Bool) (assembly := false) : Parse (Token × Array TemplateFormal) := do
  expect (if statements then "fragment" else "family")
  return (← identifier,← formals (statements && !assembly))

def localName : Parse String := do
  if ← accept ".." then return ".."
  Family.parameter false

def moreLocals : Parse Bool := do
  if (← peek).text == "<eof>" then return false
  discard (accept ",")
  return true

def definition (statements assembly : Bool) : Parse (Token × Array TemplateFormal × Option (Array String)) := do
  let (name,args) ← header statements assembly
  if !statements then return (name,args,none)
  unless ← accept "local" do return (name,args,none)
  let keys ← Family.series localName moreLocals
  unless Vive.allDistinct (args.toList.map (fun x => Family.unbraced x.key) ++ keys.toList.map Family.unbraced) do
    syntaxError name "duplicate fragment name"
  return (name,args,some keys)

def reader (statements assembly exported : Bool) : Parse (Token × Array TemplateFormal × Option (Array String)) := do
  if exported then expect "pub"
  if assembly then expect "asm"
  definition statements assembly

def spelling (capture bare : Bool) : Parse String :=
  if capture then do
    valueSpan bare
    return ""
  else textual

def operand (f : TemplateFormal) (bare : Bool) : Parse Operand := do
  let start ← get
  let text ← spelling f.input.captured (bare || f.key == "..")
  return ⟨f,text,start,← get,none⟩

def actuals (paren sep : Bool) : List TemplateFormal → Parse (List Operand)
  | [] => pure []
  | f::rest => do
    if sep then expect ","
    let value ← operand f (!paren && !rest.isEmpty)
    return value :: (← actuals paren paren rest)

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

/-- Look up the same name and private marks as an explicit interpolation. -/
def binding (origin : Option RowOrigin) (formal : String) : String × LocalKey :=
  let env := (origin.map (·.caller)).getD {}
  let key := if env.contains formal then formal else Family.unbraced formal
  let text := env.getD key formal
  let entry := (origin.bind (·.fragment)).bind (·.keys[key]?)
  let authored := if env.contains key then [] else
    ((origin.bind (·.file)).map (0,·)).toList
  (text,entry.getD {modules:=authored})

def Operand.site (x : Operand) := atToken x.begin_.tokens x.begin_.pos

/-- Read the substituted argument in the same grammar as an explicit
    cell. Its authored extent is the marker, including for a capture. -/
def supply (origin : Option RowOrigin) (gap : Operand) (f : TemplateFormal) : Option Operand := do
  let (raw,roles) := binding origin f.key
  let text ← (readLine textual gap.begin_.path raw gap.site.line).toOption
  return {gap with toTemplateFormal := f, text, supplied? := some roles}

def provided (fields : List TemplateFormal) (i n : Nat) :=
  fields.take i ++ [⟨"..",.capture (.value none),none⟩] ++ fields.drop (i+n)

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

def layout (paren : Bool) (s : Cursor) (fields : List TemplateFormal) :=
  if s.tokens.any (·.text == "..") s.pos then
    alignArguments (suffix paren s s.tokens.size) fields id
  else ArgumentRange.direct

/-- Fill the omitted suffix in declaration order. Earlier operands are already
    bound. The resulting text is checked wherever the family uses it. -/
def fillDefaults (s : Cursor) (env : Substitution.Bindings) : List TemplateFormal → Option (List Operand)
  | [] => some []
  | f::fs => do
    let some src := f.default? | none
    let value := if f.input.captured then src else Substitution.text src env
    -- Imported declarations also supply defaults. Keep the expansion on one row.
    guard (!value.contains '\n')
    let rest ← fillDefaults s (env.insert f.key value) fs
    return ⟨f,value,s,s,some {}⟩ :: rest

def explicitCount (paren : Bool) (s : Cursor) :=
  (suffix paren s s.tokens.size).length

def positional (paren : Bool) (fields : List TemplateFormal) : Parse (List Operand) := do
  unless fields.any optional do return ← actuals paren false fields
  let n := explicitCount paren (← get)
  if n ≥ fields.length then return ← actuals paren false fields
  let args ← actuals paren false (fields.take n)
  let env := Std.HashMap.ofList (args.map fun x => (x.key,x.text))
  let some rest := fillDefaults (← get) env (fields.drop n)
    | syntaxError (← peek) "expected a family argument or a single-line default"
  return args ++ rest

def arguments (origin : Option RowOrigin) (paren : Bool) (fields : List TemplateFormal) : Parse (List Operand) := do
  match layout paren (← get) fields with
  | .direct => positional paren fields
  | .invalid => syntaxError (← peek) "expected one forwarded argument range within the declared parameters"
  | .gap before _ omitted _ => readRange origin paren fields omitted before.length

def operands (params : Array TemplateFormal) (origin : Option RowOrigin := none) : Parse (List Operand) := do
  let paren ← accept "("
  let args ← arguments origin paren params.toList
  if paren then expect ")"
  return args

end Vive.Surface.Frame.DeclarationFamily
