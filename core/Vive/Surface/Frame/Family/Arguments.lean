-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Cells
import Vive.Surface.Frame.Family.Declarations
import Vive.Surface.Frame.Logical.Calls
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

def tokenOrigin (path : String) (key : LocalKey) (row : RowOrigin) (token : Token)
    (offset : Nat) (index := false) : LocalKey := Id.run do
  let written := token.lexical && row.lexical token
  let source := row.token token.column
  let scopes := source.operandUses row token.column
  let refs := source.workers row token.column
  let offsets := row.inputOffsets source token.column token.text.length
  let key := {key with
    syntaxOffsets := if written && !index then key.syntaxOffsets else (offset,written)::key.syntaxOffsets
    target? := if offset == 0 then row.fragmentBinding? token.column <|> key.target? else key.target?
    workers := if refs.isEmpty then key.workers else (offset,refs)::key.workers
    parameters := if scopes.isEmpty then key.parameters else (offset,scopes)::key.parameters}
  let marks := row.marksAt token.column token.text fun _ => source.mark? row
  -- An embedded column keeps its issuer through a continued line or a forwarded argument.
  let owners := fun (k : LocalKey) (i : Nat) => if i == 0 then k.modules else match row.owner? (token.column+i) with
    | none => k.modules
    | some site => (offset+i,site) :: k.modules
  let key := marks.foldl (init := key) fun k (i,m) =>
    {k with marks := (offset+i,m)::k.marks, modules := owners k i}
  let holes := row.holesAt token.column token.text source
  let extra := offsets.filterMap fun i =>
    if (holes.lookup i).isSome then none else
    let scopes := (row.token (token.column+i)).uses row
    if scopes.isEmpty then none else some (offset+i,scopes)
  let key := {key with parameters := extra.reverse ++ key.parameters}
  let key := holes.foldl (init:=key) fun k (i,m) =>
    let scopes := if i == 0 then [] else (row.token (token.column+i)).uses row
    let parameters := if scopes.isEmpty then k.parameters else (offset+i,scopes)::k.parameters
    {k with holes := (offset+i,m)::k.holes,modules := owners k i,parameters}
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

/-- A capture sees raw type operands. After the element of
    array<T,n>, read the count in the same grammar as T[n]. -/
private def capturedTypes? (ts : Array Token) (open_ : Nat) : Option Nat := do
  let mut depth := 1
  let mut level := 0
  let mut arrays : List Nat := []
  let mut pending := true
  for i in [open_+1:ts.size] do
    let t := ts[i]!
    let word := t.operandName.text
    let prev := ts[i-1]!
    let prior := prev.operandName.text
    let array := arrays.head? == some depth
    if array && (word matches ">" | ">>") then
      guard (level == Parser.countAfter 0 "[")
      level := 0
      arrays := arrays.tail
    let next ← Parser.angleAt ts i depth level
    -- At the first possible input boundary, require a call or member
    -- before reading further type operands.
    if pending && (word == "," || separated prev t) then
      guard ((atToken ts (Logical.Direct.afterTypes ts i depth)).text matches "(" | ".")
      pending := false
    if word == "<" && Source.memberName prior == "array" then arrays := next :: arrays
    level := Parser.countAfter level (if array && word == "," then "[" else word)
    depth := next
    if depth == 0 then
      guard ((atToken ts (i+1)).text matches "(" | ".")
      return i+1
  none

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
          let prior := if i == start then "<" else ts[i-1]!.text
          -- An array count inside angle brackets admits the same operators as T[n].
          let depth ← Parser.angleDepth prior t.text angle 0 <|>
            if angle == 0 then none else Parser.angleDepth prior t.text angle (Parser.countAfter 0 "[")
          valueEnd ts bare outer start (i+1) depth fuel true
        else
          let end_ := if t.text == "<" && outer && i ≥ angle && i > start then
            let name := ts[i-1]!
            if (Identifier.valid name.text || name.text.front == '`') && Parser.applicationStart name t then
              (capturedTypes? ts i).getD 0
            else 0
          else angle
          valueEnd ts bare outer start (i+1) end_ fuel

/-- A complete type can itself be a syntax input. The same angle list
    opens a call when it precedes value operands. -/
def inputTypes? (ts : Array Token) (start : Nat) : Option Nat := do
  let (open_,stop) ← Logical.Calls.invokedTypes? ts start ts.size
  guard (Logical.Calls.symbol ts start || ts[start]!.text == "&")
  let close := ts[stop-1]!
  guard (close.text matches ">" | ">>")
  -- A delimiter inside a value, or in the next default, cannot
  -- complete this type. The terminal can leave an outer angle open.
  let mut angles := 0
  let mut grouped := 0
  for t in ts[open_:stop] do
    if (partner? t.text).isSome then grouped := grouped+1
    else if lastPart t.text then grouped := grouped-1
    else if grouped == 0 then
      guard (t.text != "=")
      angles := Logical.Direct.depth angles t.text
  guard (angles == 0 && grouped == 0)
  let next := atToken ts stop
  guard ((next.text matches "," | ")" | "<eof>" | "[") || separated close next)
  return stop

@[inline] def valueExtent (bare : Bool) (s : Cursor) (text := false) :=
  let angle := if text then (inputTypes? s.tokens s.pos).getD 0 else 0
  ((valueEnd s.tokens bare true s.pos s.pos angle s.tokens.size).getD s.pos, angle != 0)

def valueSpan (bare : Bool) (text := false) : Parse Unit := do
  let s ← get
  let i := (valueExtent bare s text).1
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

/-- Keep the grammar inside a place subscript or a supplied type list.
    A list of separate cells cannot grant that authority. -/
def indexDepth (path typed : Bool) (depth : Nat) (t : Token) :=
  if path && t.text == "[" then depth+1 else if t.text == "]" then depth-1
  else if typed then Logical.Direct.depth depth t.text else depth

def originSpan (row : RowOrigin) (s : Cursor) (stop : Nat) :=
  let path := placeWord (atToken s.tokens s.pos).text
  let typed := (inputTypes? s.tokens s.pos).any (· ≤ stop)
  let span := tokenSpan s stop (0,0,({} : LocalKey)) fun (i,depth,key) t gap =>
    let offset := if gap then i+1 else i
    (offset+t.text.length,indexDepth path typed depth t,tokenOrigin s.path key row t offset (depth != 0))
  (span.1,span.2.2)

/-- Punctuation is grammar. A single template token denotes a name or literal. -/
def atom (t : Token) :=
  t.text.front.isDigit || Core.ByteLiterals.quoted t.text || Core.ByteLiterals.packed t.text ||
    Template.namePart Family.placeCell t

/-- A template input supplies a whole selection. A leading dot can
    start a constructor or a fractional literal. Vacancy and refusal
    markers belong to the declaration or instruction that uses them. -/
def invalidOperand? (s : Cursor) (stop : Nat) : Option Token := Id.run do
  for i in [s.pos:stop] do
    let t := s.tokens[i]!
    let op := t.text
    if op == "?" then return some t
    if !(op matches "." | "::" | ":") then continue
    let next := (atToken s.tokens (i+1)).text
    if i+1 == stop || (next matches ")" | "]" | ",") then return some t
    if i == s.pos || (s.tokens[i-1]!.text matches "(" | "[" | ",") then
      let call := next == "(" || i+2 < stop && (atToken s.tokens (i+2)).text == "("
      if op != "." || !(call || next.front.isDigit) then return some t
  return none

/-- Keep the authored grouping of a template operand. -/
def textual : Parse String := do
  let s ← get
  if ← accept "(" then
    let _ ← Family.series (valueSpan false) (accept ",")
    expect ")"
  else
    valueSpan true true
    let first := atToken s.tokens s.pos
    if (← get).pos == s.pos+1 && !atom first then
      syntaxError first "expected a name or literal as a template input"
  let stop := (← get).pos
  match invalidOperand? s stop with
  | some t => syntaxError t <| if t.text == "?" then
      "remove '?' from this template input. For a vacant slot, pass a signature"
    else "write the complete selection in one template input"
  | none => return tokenText s stop

def mode? : String → Option TemplateInput
  | "syntax" => some .text
  | "place" => some (.capture .place)
  | "static" => some (.capture .constant)
  | _ => none

def mode (runtime : Bool) : Parse (Option TemplateInput) := do
  if !runtime then return some (if ← accept "static" then .capture .constant else .text)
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
  if let some t := Parser.typeHyphen? s (s.pos+n) ty.val then
    syntaxError t (Parser.hyphenIssue t).message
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

def spelling (input : TemplateInput) (bare : Bool) : Parse String :=
  if input.captured then do
    let s ← get
    valueSpan bare
    let last ← get
    return if input matches .capture .constant then tokenText s last.pos else ""
  else textual

/-- A supplied minus belongs to its literal. Group the complete
    operand for expansion while keeping the authored default. -/
def boundSpelling (f : TemplateFormal) (text : String) :=
  if !f.input.captured && text.front == '-' && Substitution.numberSpelling text then
    "(" ++ text ++ ")" else text

def operand (f : TemplateFormal) (bare : Bool) : Parse Operand := do
  let start ← get
  let text ← spelling f.input (bare || f.key == "..")
  return ⟨f,boundSpelling f text,start,← get,none⟩

/-- The explicit prefix follows the formals from the left. Inputs after
    a forwarding range align from the right. If a possible type ends in
    a value capture, keep the expression boundaries within that span. -/
def suffix (paren : Bool) (s : Cursor) (fields : List TemplateFormal) : List Bool :=
  (scan s fields false s.tokens.size s.tokens.size).1
where
  scan (s : Cursor) (fields : List TemplateFormal) (tail : Bool) (limit : Nat) : Nat → List Bool × List TemplateFormal
    | 0 => ([],fields)
    | fuel+1 =>
      let pos := if paren && (atToken s.tokens s.pos).text == "," then s.pos+1 else s.pos
      if pos ≥ limit then ([],fields) else
      let cursor := {s with pos}
      let text := tail || fields.head?.any (fun f => !f.input.captured)
      let (stop,typed) := valueExtent (!paren) cursor text
      if stop == pos then ([],fields) else
      let gap := stop == pos+1 && (atToken s.tokens pos).text == ".."
      let reverse := gap && fields.any (fun f => !f.input.captured)
      let next := if tail then fields else if reverse then fields.reverse else fields.tail
      let (rest,left) := scan {s with pos:=stop} next (tail || reverse) limit fuel
      if tail && typed && left.head?.any (·.input.captured) then
        let pieces := (scan s [] false stop fuel).1
        (pieces ++ rest,left.drop pieces.length)
      else (gap :: rest,left.tail)

/-- A marked private column forwards its selected root. -/
def roleAlias? (lookup : String → Option StatementInput) (name : String) : Option String := do
  let arg ← lookup (Family.bindingName name)
  let mark ← arg.marks.lookup 0
  guard (mark.width == arg.text.length && mark.spelling?.any (fun k => Family.roleKey k == name))
  return privateSymbol arg.text

def Operand.site (x : Operand) := atToken x.begin_.tokens x.begin_.pos

/-- Keep the marks and file of the argument that supplies the role. -/
def binding (origin : Option RowOrigin) (key : String) : String × LocalKey :=
  let supplied := origin.bind fun row => row.caller[key]?
  let text := supplied.getD key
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
  (text,{role with modules})

/-- A default has no caller tokens. Evaluate its source under the
    preceding bindings after this invocation has its private names. -/
def defaultOperand (s : Cursor) (f : TemplateFormal) : Option Operand := do
  let src ← f.default?
  guard (!src.contains '\n')
  return ⟨f,boundSpelling f src,s,s,some {}⟩

/-- A range inside a worker also offers the lexical role at the marker. -/
@[inline] def rangeRoles (origin : Option RowOrigin) (gap : Operand) (f : TemplateFormal)
    (text : String) (roles : LocalKey) : LocalKey :=
  origin.elim roles fun row =>
    if row.fragment.any (fun scope => !scope.workerInputs.isEmpty &&
        scope.workerInputs.contains (scope.positions.suffix (row.column gap.site.column - 1)).bsize) then
      let name := Family.roleKey f.key
      let label := f.key
      let alias := (roleAlias? row.input? name).getD label
      roles.offer ⟨label,0,row.file,row.instance?,row.statement?,text.length,some alias⟩
    else roles

/-- A fixed target inside a generated procedure sees its lexical names.
    A supplied fragment target can forward only declared syntax inputs. -/
def visibleRole (origin : Option RowOrigin) (gap : Operand) (f : TemplateFormal) :=
  f.input.captured || origin.all fun row =>
    let ts := gap.begin_.tokens
    let selected := ts[0]?.any (·.text == "expand") &&
      ts[1]?.any fun t => !(row.token t.column matches .literal)
    (row.statement?.isNone && !selected) || row.caller.contains f.key

/-- Forward an already bound input with its original lexical roles.
    An optional formal always takes its own declared default. -/
def supply (origin : Option RowOrigin) (gap : Operand) (f : TemplateFormal) : Option Operand := do
  if optional f then return ← defaultOperand gap.begin_ f
  guard (visibleRole origin gap f)
  let (text,roles) := binding origin f.key
  guard (!text.contains '\n')
  return {gap with toTemplateFormal := f, text, supplied? := some (rangeRoles origin gap f text roles)}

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
  let positions := if spread || count then suffix paren s fields else []
  let limit := if paren then 0 else fields.length
  (if spread then alignArguments positions fields id else ArgumentRange.direct,
   if count then min limit positions.length else limit)

def arguments (origin : Option RowOrigin) (paren : Bool) (fields : List TemplateFormal) : Parse (List Operand) := do
  let plan := layout paren (← get) fields
  match plan.1 with
  | .direct => actuals paren false plan.2 fields
  | .invalid => syntaxError (← peek) "expected one forwarded argument range within the declared parameters"
  | .gap before _ omitted _ => readRange origin paren fields omitted before.length

/-- Only a literal opening parenthesis starts a template argument list.
    A parenthesized input remains one operand. -/
def argumentList (origin : Option RowOrigin) (first : Token) :=
  first.text == "(" && origin.all fun row => row.token first.column matches .literal

def operands (params : Array TemplateFormal) (origin : Option RowOrigin := none) : Parse (List Operand) := do
  let paren := argumentList origin (← peek)
  if paren then discard take
  let args ← arguments origin paren params.toList
  if paren then expect ")"
  return args

end Vive.Surface.Frame.DeclarationFamily
