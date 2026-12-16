-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Cells
import Vive.Surface.Frame.Family.Declarations
import Vive.Surface.Frame.Range
import Vive.Surface.Frame.Substitution
import Vive.Surface.Frame.TypePolicy

/-! Read template parameters and arguments. Both declarations and calls
    preserve text, capture sites and the extent of a forwarded range. -/
namespace Vive.Surface.Frame.DeclarationFamily

/-- Only a fragment can end its bare parameter list with local names. -/
def moreParameters (fragment : Bool) : Parse Bool := do
  let next := (← peek).text
  return (!fragment || next != "local") && next != "<eof>"

def tokenOrigin (path : String) (key : LocalKey) (row : RowOrigin) (token : Token) (offset : Nat) : LocalKey := Id.run do
  let source := row.token token.column
  let scopes := source.operandUses row token.column
  let key := {key with parameters := if scopes.isEmpty then key.parameters else (offset,scopes)::key.parameters}
  let refs := source.workers row token.column
  let key := if refs.isEmpty then key else {key with workers := (offset,refs) :: key.workers}
  let marks := row.marksAt token.column token.text fun _ => source.mark? row
  let key := {key with marks := marks.foldl (fun acc (i,m) => (offset+i,m)::acc) key.marks}
  let holes := row.holesAt token.column token.text source
  let extra := (row.inputOffsets source token.column token.text.length).filterMap fun i =>
    if (holes.lookup i).isSome then none else
    let scopes := (row.token (token.column+i)).uses row
    if scopes.isEmpty then none else some (offset+i,scopes)
  let key := {key with parameters := extra.reverse ++ key.parameters}
  let key := holes.foldl (init:=key) fun k (i,m) =>
    let modules := if i == 0 then k.modules else match row.owner? (token.column+i) with
      | none => k.modules
      | some site => (offset+i,site) :: k.modules
    let scopes := if i == 0 then [] else (row.token (token.column+i)).uses row
    let parameters := if scopes.isEmpty then k.parameters else (offset+i,scopes)::k.parameters
    {k with holes := (offset+i,m)::k.holes,modules,parameters}
  let site? := source.owner? (if token.text == ".." then row.rangeSite? path else row.literal?)
  if let some site := site? then
    return {key with modules := (offset,site) :: key.modules}
  return key

def partner? : String → Option String
  | "(" => some ")"
  | "[" => some "]"
  | "{" => some "}"
  | _ => none

def lastPart (t : String) := ["<eof>",";",")","]","}"].contains t

def atToken (ts : Array Token) (i : Nat) := ts[i]?.getD (Cursor.terminal ts)

private def separated (a b : Token) := a.line < b.line || a.endColumn < b.column

/-- An attached group can contain brackets and nested commas. For an
    annotation the angle is its type depth. For an actual operand it
    marks the end of a specialized call, excluding comparisons. -/
def valueEnd (ts : Array Token) (bare outer : Bool) (start i angle fuel : Nat)
    (typed := false) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel+1 =>
    let t := atToken ts i
    let outside := angle == 0 || (!typed && i ≥ angle)
    if lastPart t.text || (outer && outside && (t.text == "," || (typed && t.text == "=") ||
        (bare && i > start && separated ts[i-1]! t))) then
      if typed && angle != 0 then none else some i
    else match partner? t.text with
      | some close => do
        let j ← valueEnd ts false false start (i+1) 0 fuel
        guard ((atToken ts j).text == close)
        valueEnd ts bare outer start (j+1) angle fuel typed
      | none =>
        if typed then do
          let depth ← Parser.angleDepth (if i == start then "<" else ts[i-1]!.text) t.text angle 0
          valueEnd ts bare outer start (i+1) depth fuel true
        else
          let end_ := if t.text == "<" && outer && i ≥ angle && i > start then
            let name := ts[i-1]!
            if Identifier.valid name.text || name.text.front == '`' then
              (Parser.applicationEnd ts i name t).getD 0
            else 0
          else angle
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

/-- A gap contracts to one space in both the text and its origin map. -/
@[inline] def tokenSpan (s : Cursor) (stop : Nat) (init : α) (step : α → Token → Bool → α) :=
  (stop-s.pos).fold (fun j _ a =>
    let i := s.pos+j
    let t := atToken s.tokens i
    step a t (j != 0 && separated s.tokens[i-1]! t)) init

def tokenText (s : Cursor) (stop : Nat) :=
  if stop-s.pos == 1 then (atToken s.tokens s.pos).text
  else tokenSpan s stop "" fun text t gap => (if gap then text.push ' ' else text) ++ t.text

def originSpan (row : RowOrigin) (s : Cursor) (stop : Nat) :=
  tokenSpan s stop (0,({} : LocalKey)) fun (i,key) t gap =>
    let offset := if gap then i+1 else i
    (offset+t.text.length,tokenOrigin s.path key row t offset)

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

/-- Keep a type together through nested applications and dimensions.
    Outside these, a gap can start the next bare parameter. -/
def inputType? (s : Cursor) : Option (TemplateType × Nat) := do
  let root := (atToken s.tokens s.pos).text
  guard (Identifier.valid (Source.memberName root) true || root == "&" || root == "{")
  let last ← valueEnd s.tokens true true s.pos s.pos 0 s.tokens.size true
  guard (s.pos < last)
  let spelling := tokenText s last
  if h : spelling.contains '\n' = false then return (⟨spelling,h⟩,last-s.pos)
  none

def typedInput : Parse TemplateType := do
  let s ← get
  let some (ty,n) := inputType? s | syntaxError (← peek) "expected a fragment input type"
  set {s with pos := s.pos+n}
  return ty

/-- Only the ordinary runtime binder takes a type annotation. -/
def formalInput (chosen : Option TemplateInput) : Parse TemplateInput := do
  if let some input := chosen then return input
  unless ← accept ":" do return .capture (.value none)
  return .capture (.value (some (← typedInput)))

def fallback : Parse (Option String) := do
  if ← accept "=" then return some (← textual)
  return none

/-- Inferred locals accept either spelling of an ordinary place. -/
def placeKey (name : String) :=
  if booleanWord name || name.contains '-' then "`" ++ name ++ "`" else name

def formal (runtime : Bool) : Parse TemplateFormal := do
  let chosen ← mode runtime
  let key ← Family.parameter false
  return ⟨key,← formalInput chosen,← fallback⟩

def moreFormals (fragment paren : Bool) : Parse Bool :=
  if paren then accept "," else moreParameters fragment

def optional (f : TemplateFormal) := f.default?.isSome

def trailing (fields : List TemplateFormal) :=
  (fields.dropWhile fun f => !optional f).all optional

def listFormals (runtime fragment paren : Bool) : Parse (Array TemplateFormal) := do
  let fields ← Family.series (formal runtime) (moreFormals fragment paren)
  if paren then expect ")"
  unless Vive.allDistinct (fields.toList.map (fun x => Family.roleKey x.key)) do
    syntaxError (← peek) "duplicate family parameter"
  unless trailing fields.toList do
    syntaxError (← peek) "required family parameters must precede defaults"
  return fields

def formals (runtime fragment : Bool) : Parse (Array TemplateFormal) := do
  if ← accept "(" then
    if ← accept ")" then return #[]
    listFormals runtime fragment true
  else
    unless ← moreParameters fragment do return #[]
    listFormals runtime fragment false

def header (statements : Bool) (assembly := false) : Parse (Token × Array TemplateFormal) := do
  expect (if statements then "fragment" else "family")
  return (← Parser.memberName "a template",← formals (statements && !assembly) statements)

def moreLocals : Parse Bool := do
  if (← peek).text == "<eof>" then return false
  discard (accept ",")
  return true

def definition (statements assembly : Bool) : Parse (Token × Array TemplateFormal × Option (Array String)) := do
  let (name,args) ← header statements assembly
  if !statements then return (name,args,none)
  unless ← accept "local" do return (name,args,none)
  let keys ← Family.series (Family.parameter false) moreLocals
  unless Vive.allDistinct (args.toList.map (fun x => Family.roleKey x.key) ++ keys.toList.map Family.roleKey) do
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

/-- A required role uses its place key first, then the other syntax spellings. -/
@[inline] def supplied? (lookup : String → Option α) (key : String) : Option α :=
  lookup key <|>
    let name := Source.memberName key
    lookup (if name == key then "`" ++ name ++ "`" else name) <|>
      lookup ("{" ++ name ++ "}") <|> lookup ("{`" ++ name ++ "`}")

/-- A protected column can have a private root even when a syntax
    input already occupies its bare spelling. -/
def roleAlias? (lookup : String → Option StatementInput) (name : String) :=
  supplied? (fun key => do
    let arg ← lookup key
    let mark ← arg.marks.lookup 0
    guard (mark.width == arg.text.length && mark.spelling?.any (fun k => Family.roleKey k == name))
    return privateSymbol arg.text) name

def Operand.site (x : Operand) := atToken x.begin_.tokens x.begin_.pos

/-- Keep the marks and file of the argument that supplies the role. -/
def binding (origin : Option RowOrigin) (gap : Operand) (formal : String) : String × LocalKey := Id.run do
  let formal := placeKey (Family.roleKey formal)
  let quoted := reserved formal
  let spelling := if quoted then spellName formal else formal
  -- A copied marker belongs to the file or fragment that supplied it.
  if let some row := origin then
    unless row.token gap.site.column matches .literal do
      let owner? := row.rangeOwner? gap.begin_.path gap.site.column
      let found := (owner?.bind (·.roles?)).bind fun scope => supplied? scope.find? formal
      let some arg := found | return (spelling,{modules := (owner?.map (0,·)).toList})
      let modules := (List.range arg.text.length).filterMap fun i => (arg.owner? i).map (i,·)
      let workers := if arg.workers.isEmpty then [] else [(0,arg.workers)]
      return (arg.text,{marks := arg.marks.reverse,holes := arg.holes,modules,workers,parameters := arg.parameters})
  let supplied := origin.bind fun row => supplied? (fun k => row.caller[k]?.map (k,·)) formal
  let (key,text) := supplied.getD (formal,spelling)
  let entry := (origin.bind (·.fragment)).bind (·.keys[key]?)
  let role := entry.getD {}
  -- A range passes the input through this body just like an explicit hole.
  let role := if role.declared || supplied.isNone then role else
    origin.elim role fun row =>
      let source := TokenOrigin.bound key entry 0
      let scopes := source.uses row
      let role := if scopes.isEmpty then role else
        {role with parameters := (0,scopes) :: role.parameters.filter (·.1 != 0)}
      let mark := row.holeAt? text.toSubstring fun _ => source
      mark.elim role fun m => {role with holes := role.holes.filter (·.1 != 0) ++ [(0,m)]}
  let modules := if role.declared || supplied.isNone then
      ((origin.bind (·.literal?)).map (0,·)).toList
    else role.modules
  -- A forwarded place is an operand even if its name can start an expression.
  let marks := if quoted && role.declared then
      role.marks.map fun (i,m) => (i,m.atKey spelling)
    else role.marks
  -- Use.columnNames keeps the public label of a wrapped column beside
  -- a protected name. A range selects that column through its hole.
  let text := if role.declared && text == key then "{" ++ key ++ "}" else text
  return (text,{role with marks,modules})

/-- A default has no caller tokens. Evaluate its source under the
    preceding bindings after this invocation has its private names. -/
def defaultOperand (s : Cursor) (f : TemplateFormal) : Option Operand := do
  let src ← f.default?
  guard (!src.contains '\n')
  return ⟨f,src,s,s,some {}⟩

/-- A range inside a worker also offers the lexical role at the marker. -/
@[inline] def rangeRoles (origin : Option RowOrigin) (gap : Operand) (f : TemplateFormal)
    (text : String) (roles : LocalKey) : LocalKey :=
  origin.elim roles fun row =>
    if row.fragment.any (fun scope => !scope.workerInputs.isEmpty &&
        scope.workerInputs.contains (scope.positions.suffix (row.column gap.site.column - 1)).bsize) then
      let name := Family.roleKey f.key
      let label := spellName name
      let alias := (roleAlias? row.input? name).getD label
      roles.offer ⟨label,0,row.file,row.instance?,row.statement?,text.length,some alias⟩
    else roles

/-- A bare range in a statement fragment supplies its own bindings.
    A marker supplied as syntax keeps the scope of its author. -/
def visibleRole (origin : Option RowOrigin) (gap : Operand) (f : TemplateFormal) : Bool := Id.run do
  if f.input.captured then return true
  let some row := origin | return true
  let some scope := (row.rangeOwner? gap.begin_.path gap.site.column).bind (·.roles?) | return true
  if scope matches .declaration _ then
    -- A supplied fragment is selected before the generated procedure
    -- binds its locals. Forward syntax from the declaring template.
    let ts := gap.begin_.tokens
    unless ts[0]?.any (·.text == "expand") &&
        ts[1]?.any (fun t => !(row.token t.column matches .literal)) do return true
  return (supplied? scope.find? (placeKey (Family.roleKey f.key))).isSome

/-- A range supplies a whole operand. Its selected parts cross the same
    body as an explicitly written argument. -/
def rangeKey (origin : Option RowOrigin) (roles : LocalKey) (text : String) (s : Cursor) : LocalKey := Id.run do
  let selector := text.front == '['
  if !selector && roles.holes.isEmpty && !text.contains '{' then return roles
  let some site := origin.bind (·.statement?) | return roles
  let prior := Std.HashMap.ofList roles.parameters
  let scopes := fun i => (site,OperandUse.selected none) :: prior.getD i []
  let mut parameters := prior
  let first := if selectedPart none 0 text then 0 else 1
  for t in s.tokens[first:s.pos] do
    if selector || t.text == "{" then
      let i := t.column-1
      parameters := parameters.insert i (scopes i)
  for (i,m) in roles.holes do
    if selectedPart (some m) i text then
      parameters := parameters.insert i (scopes i)
  return {roles with parameters := parameters.toList}

def rangeText (origin : Option RowOrigin) (roles : LocalKey) : Parse (String × LocalKey) := do
  let text ← textual
  return (text,rangeKey origin roles text (← get))

/-- A required name occupies the range marker, including for a capture. -/
def supply (origin : Option RowOrigin) (gap : Operand) (f : TemplateFormal) : Option Operand := do
  if optional f then return ← defaultOperand gap.begin_ f
  guard (visibleRole origin gap f)
  let (raw,roles) := binding origin gap f.key
  let (text,roles) ← (readLine (rangeText origin roles) gap.begin_.path raw gap.site.line).toOption
  let roles := rangeRoles origin gap f text roles
  return {gap with toTemplateFormal := f, text, supplied? := some roles}

def defaultsHere (paren : Bool) (n : Nat) (f : TemplateFormal) (s : Cursor) :=
  if paren then optional f && (atToken s.tokens s.pos).text == ")" else n == 0

def actuals (paren sep : Bool) (n : Nat) (fields : List TemplateFormal) : Parse (List Operand) :=
  go sep n fields []
where
  -- Complete the optional separator before returning to the tail-recursive loop.
  next (sep many : Bool) (f : TemplateFormal) : Parse Operand := do
    if sep then expect ","
    operand f many

  go (sep : Bool) (n : Nat) : List TemplateFormal → List Operand → Parse (List Operand)
    | [], rev => pure rev.reverse
    | f::rest, rev => do
      let s ← get
      if defaultsHere paren n f s then
        let some xs := (f::rest).mapM (defaultOperand s)
          | syntaxError (← peek) "expected a family argument or a single-line default"
        return rev.reverseAux xs
      else
        let value ← next sep (!paren && n > 1) f
        go paren (n-1) rest (value :: rev)

def provided (fields : List TemplateFormal) (i n : Nat) :=
  fields.take i ++ [⟨"..",.capture (.value none),none⟩] ++ fields.drop (i+n)

def fill (origin : Option RowOrigin) (args : List Operand) (i : Nat) (omitted : List TemplateFormal) : Option (List Operand) := do
  let gap ← args[i]?
  guard (gap.site.text == ".." && gap.last.pos == gap.begin_.pos + 1)
  let middle ← omitted.mapM (supply origin gap)
  return args.take i ++ middle ++ args.drop (i+1)

def readRange (origin : Option RowOrigin) (paren : Bool) (fields omitted : List TemplateFormal)
    (i : Nat) : Parse (List Operand) := do
  let written := provided fields i omitted.length
  let args ← actuals paren false written.length written
  let some result := fill origin args i omitted |
    let gap? := args[i]?
    let key? := gap?.bind fun gap => omitted.find? fun f => !optional f && !visibleRole origin gap f
    syntaxError (gap?.elim (← peek) Operand.site) (key?.elim "expected '..' as a complete template argument"
      fun f => s!"no visible binding for syntax input '{f.key}' to forward. Pass it explicitly.")
  return result

/-- Delimit a range and count bare captures in the same scan. The
    last bare capture can span spaces. Parenthesized defaults start
    at the closing delimiter. -/
@[inline] def layout (paren : Bool) (s : Cursor) (fields : List TemplateFormal) :=
  let spread := s.tokens.any (·.text == "..") s.pos
  let count := !paren && fields.any optional
  let positions := if spread || count then suffix paren s s.tokens.size else []
  let limit := if paren then 0 else fields.length
  (if spread then alignArguments positions fields id else ArgumentRange.direct,
   if count then min limit positions.length else limit)

def arguments (origin : Option RowOrigin) (paren : Bool) (fields : List TemplateFormal) : Parse (List Operand) := do
  let plan := layout paren (← get) fields
  match plan.1 with
  | .direct => actuals paren false plan.2 fields
  | .invalid => syntaxError (← peek) "expected one forwarded argument range within the declared parameters"
  | .gap before _ omitted _ => readRange origin paren fields omitted before.length

/-- Parentheses from a forwarded worker expression still delimit
    that expression when a fragment takes a single input. -/
def argumentList (params : Array TemplateFormal) (origin : Option RowOrigin) (first : Token) : Bool :=
  first.text == "(" && !(params.size == 1 && origin.any fun row =>
    let src := row.token first.column
    !(src.workers row first.column).isEmpty || match src with
      | .bound _ (some key) 0 => !key.workers.isEmpty
      | _ => false)

def operands (params : Array TemplateFormal) (origin : Option RowOrigin := none) : Parse (List Operand) := do
  let paren := argumentList params origin (← peek)
  if paren then discard take
  let args ← arguments origin paren params.toList
  if paren then expect ")"
  return args

end Vive.Surface.Frame.DeclarationFamily
