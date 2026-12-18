-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Source.AssemblyText
import Vive.Source.Selectors
import Vive.Surface.Frame.Logical.Calls
import Vive.Surface.Frame.Family.Workers
import Vive.Surface.Frame.Family.Effects
import Vive.Surface.Syntax.Scope
import Vive.Surface.Frame.Codes.Data
import Vive.Surface.Frame.Origins
import Vive.Surface.Frame.Family.Directive
import Vive.Surface.Frame.Family.Group

/-! Template definitions, their providers and the bindings retained for an expansion. -/
namespace Vive.Surface.Frame

/-- An annotation is inserted into one generated binding line. -/
abbrev TemplateType := {s : String // s.contains '\n' = false}

inductive TemplateBinding where
  | value (type? : Option TemplateType)
  | place
  | constant
  deriving Inhabited

inductive TemplateInput where
  | text
  | capture (binding : TemplateBinding)
  deriving Inhabited

def TemplateInput.captured (input : TemplateInput) := input matches .capture _

structure TemplateFormal where
  key : String
  input : TemplateInput
  default? : Option String := none
  deriving Inhabited

def selectorInput (file : String) (first : Nat) (body : Array String) (i : Nat) :=
  let (stop,text) := FamilyBody.group body i true
  (stop,Thunk.mk fun _ => rowTemplate <$> lex file text (first+i))

structure AssemblyHead where
  text : Substring
  expands : Bool
  instructions : Bool
  selects : Bool

def AssemblyHead.read (line : String) : AssemblyHead :=
  let row := line.toSubstring
  let text := row.trimLeft
  ⟨text,FamilyDirective.invokes row,Source.AssemblyText.header row,FamilyDirective.starts text "static"⟩

def AssemblyHead.padding (h : AssemblyHead) := h.text.startPos.byteIdx

/-- Each instance shares the row margin and any selector's tokens and
    extent. Report lexical errors only when expansion visits the row. -/
def selectorInputs (file : String) (first : Nat) (body : Array String) (asm : Bool) :=
  if !asm then Thunk.pure #[] else Thunk.mk fun _ => body.mapIdx fun i line =>
    let head := AssemblyHead.read line
    (head,if head.selects then some (selectorInput file first body i) else none)

inductive CapturedSignature where
  | inputs (group : PublishedInputs) (binders : Array Token)
  | whole (signature : Logical.SignatureTemplate)

/-- The lexical slots that open at each row and their exclusive end. -/
structure FragmentScopes where
  names : Array String
  openings : Array (Nat × List String)

structure FragmentLocals where
  keys : Array String := #[]
  prefixes : Array String := #[]
  workers : WorkerSites := #[]
  scopes? : Option FragmentScopes := none
  effects : Array TemplateEffect := #[]

/-- Three operands select a named field. The four-operand form supplies
    an offset and format separately. Both call spellings use the same reader. -/
private def byteFieldInput? (ts : Array Token) (i : Nat) : Option Token := do
  guard (ts[i]?.any (·.text == "bytes"))
  let (op,c) ← (Pass.finish reference {path := "",tokens := ts,pos := i}).toOption
  guard (op.text matches "bytes.read" | "bytes.write")
  let arg : Parse (Option Token) := do
    let first := (← get).pos
    discard (skipWord [",",")"])
    let c ← get
    return if c.pos == first+1 then c.tokens[first]? else none
  let (args,_) ← (Pass.finish (parseOperands (fun _ => none) arg) c).toOption
  guard (args.length == 3)
  let words := op.text :: args.map (·.elim "" Token.text)
  let (field,_) ← args.zipIdx.find? (fun (_,k) => Source.operandRole words (k+1) == .selector)
  field

/-- An outcome test and its inline statement can both select fields. -/
private def byteFieldInputs (raw : Array Token) : List Token :=
  if !raw.any (·.text == "bytes") then [] else
    let row := if raw[1]?.any (·.text == ":") then raw.extract 2 raw.size else raw
    let ts := Logical.placeCalls row
    let heads := (Logical.Calls.testHead? ts 0).toList ++ [Logical.Calls.inlineStart ts 0 (ts.size-1)]
    heads.filterMap (byteFieldInput? ts)

/-- Only a whole receiver can name a supplied catalog. A type can
    see all inputs. A default can see only preceding inputs. -/
def catalogSlots (params : Array TemplateFormal) (rows : Array (Array Token)) : Std.HashSet String := Id.run do
  if !params.any (!·.input.captured) then return {}
  let collect := fun (used : Std.HashSet String) (ts : Array Token) => Id.run do
    if !ts.any (·.text == "::") then return used
    let mut used := used
    for i in [1:ts.size] do
      if ts[i]!.text != "::" then continue
      if i ≥ 2 then
        let prev := ts[i-2]!.text
        if prev == "." || Template.adjacent ts (i-2) &&
            (Template.nameChar prev.back || prev.back == '`' || prev.back == '}') then continue
      used := used.insert (slotName ts[i-1]!.text)
    return used
  let read := fun used (text : String) =>
    if !Vive.Text.hasPair text ':' then used else
      (lex "" text 1).toOption.elim used fun ts => collect used (rowTemplate ts)
  let mut used := rows.foldl collect {}
  for p in params do
    if let .capture (.value (some ty)) := p.input then used := read used ty.val
  let mut names : Std.HashSet String := {}
  for p in params.toList.reverse do
    if !p.input.captured && used.contains p.key then names := names.insert p.key
    if let some text := p.default? then used := read used text
  return names

/-- Expansion resolves fragments in declaration order. A forwarded input can serve several roles. -/
structure OperandRoles where
  fragments : Std.HashSet String := {}
  catalogs : Std.HashSet String := {}
  fields : Std.HashSet String := {}
  fragmentOrder : List String := []
  error? : Option (Token × String) := none

/-- Literal catalog rows can spell directive keywords. Keep their column
    references in the catalog scan and their names out of the head readers. -/
def directiveRows (rows : Array (Array Token)) : Array (Array Token) := Id.run do
  let mut members : Option (Nat × Bool) := none
  let mut out := Array.mkEmpty rows.size
  for ts in rows do
    let head := ts[0]!
    if head.text == "<eof>" then continue
    if let some (margin,projected) := members then
      if margin < head.column then
        if projected then
          let op := FamilyDirective.operation ts 0
          if head.text == "expand" || head.text == "static" && (op == "for" || FamilyDirective.staged (some op)) then
            out := out.push ts
        continue
    let start := (head.text == "pub").toNat
    let staged := ts[start]!.text == "static"
    let i := start + staged.toNat
    let kind := ts[i]!.text
    members := if (kind matches "codes" | "table") && !Logical.Layout.Line.destination ts[i+1]!.text then
      some (head.column,staged && (kind == "codes" || ts[ts.size-2]!.text == "="))
    else none
    out := out.push ts
  return out

/-- A fragment input occupies an entire declaration position. A
    written module path is lexical and cannot take a supplied prefix. -/
def operandRoles (params : Array TemplateFormal) (rows : Array (Array Token))
    (heads := directiveRows rows) : OperandRoles := Id.run do
  let catalogs := catalogSlots params rows
  let mut used : Std.HashSet String := {}
  let mut fields : Std.HashSet String := {}
  let inputs := Core.deferredIndex fun _ => Std.HashSet.ofArray (params.map (·.key))
  let hasInputs := params.any (!·.input.captured)
  for ts in heads do
    if hasInputs then
      for t in byteFieldInputs ts do
        let key := slotName t.text
        if catalogs.contains key || used.contains key then
          return {error? := some (t,s!"use a separate input for byte field '{key}'")}
        fields := fields.insert key
    unless ts[0]!.text == "expand" && !Template.adjacent ts 0 do continue
    let name := ts[1]!
    let bad := {error? := some (name,"expected a complete fragment name after expand") : OperandRoles}
    let .ok _ stop := reference {path := "",tokens := ts,pos := 1} | return bad
    let first := Family.operandKey name.text
    let input := inputs.get.contains first
    let last := ts[stop.pos-1]!
    let joined := ts[stop.pos]?.any fun t =>
      t.column == last.endColumn && (t.text.front == '{' || t.text.front == '`')
    if joined || input && stop.pos > 2 then return bad
    if catalogs.contains first then
      return {error? := some (name,s!"use separate inputs for fragment and catalog '{first}'")}
    if input && fields.contains first then
      return {error? := some (name,s!"use a separate input for byte field '{first}'")}
    if input then used := used.insert first
  let names := fun (keys : Std.HashSet String) =>
    params.filterMap fun p => if !p.input.captured && keys.contains p.key then some p.key else none
  let fragments := names used
  return {fragments := .ofArray fragments, catalogs, fields := .ofArray (names fields), fragmentOrder := fragments.toList}

/-- The authored template and its defining scope travel with a package. -/
structure TemplateSource where
  headerText : String := ""
  body : Array String
  file : String
  firstLine : Nat
  indent : Nat
  statements : Bool
  arithmetic : Source.ArithmeticMode
  assembly : Bool := false
  /-- Private signatures and published inputs keep their declaring scope. -/
  signature? : Option CapturedSignature := none
  /-- An expansion can publish a declaration authored in a separate file. -/
  sourceSite? : Option (String × Nat × Nat) := none
  exported : Bool := false
  roles : RoleDirectives := #[]

structure DeclarationFamily extends TemplateSource where
  parameters : Array TemplateFormal
  locals : FragmentLocals := {}
  literal : Source.AssemblyText.Literals body assembly := ⟨_,rfl⟩
  selectors : {data // data = selectorInputs file firstLine body assembly} := ⟨_,rfl⟩
  operandData : {data // data = Thunk.mk (fun _ => Frame.operandRoles parameters (FragmentLocals.logicalRows body))} := ⟨_,rfl⟩

def DeclarationFamily.operandRoles (d : DeclarationFamily) := d.operandData.val

def DeclarationFamily.fragmentInputs (d : DeclarationFamily) := d.operandRoles.get.fragmentOrder

def DeclarationFamily.head (d : DeclarationFamily) (i : Nat) := AssemblyHead.read d.body[i]!

@[inline] private def savedHead (d : DeclarationFamily) (i : Nat) :=
  match d.selectors.val.get[i]? with
  | some row => row.1
  | none => AssemblyHead.read d.body[i]!

@[csimp] private theorem head_eq : DeclarationFamily.head = savedHead := by
  funext d i
  simp only [DeclarationFamily.head,savedHead,d.selectors.property,selectorInputs,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  cases d.assembly <;> simp [Thunk.get,Thunk.pure,Array.getElem?_mapIdx]
  cases d.body[i]? <;> rfl

def DeclarationFamily.selector (d : DeclarationFamily) (i : Nat) :=
  match d.selectors.val.get[i]? with
  | some (_,some result) => result
  | _ => selectorInput d.file d.firstLine d.body i

theorem DeclarationFamily.selector_eq (d : DeclarationFamily) (i : Nat) :
    d.selector i = selectorInput d.file d.firstLine d.body i := by
  simp only [selector,d.selectors.property,selectorInputs]
  cases d.assembly <;> simp [Thunk.get,Thunk.pure,Array.getElem?_mapIdx]
  cases d.body[i]? with
  | none => rfl
  | some row => by_cases ok : (AssemblyHead.read row).selects <;> simp [ok]

def DeclarationFamily.inputs? (s : DeclarationFamily) :=
  match s.signature? with
  | some (.inputs group ..) => some group
  | _ => none

def DeclarationFamily.declarationSite (d : DeclarationFamily) : String × Nat × Nat :=
  d.sourceSite?.getD (d.file,d.firstLine-1,1)

/-- Import aliases share an identity. Equal spellings in different
    modules can designate different templates on the same call path. -/
def DeclarationFamily.definitionId (f : DeclarationFamily) := (f.file,f.firstLine)

def DeclarationFamily.statement? (f : DeclarationFamily) :=
  if f.statements && !f.assembly then some f.definitionId else none

def DeclarationFamily.names (f : DeclarationFamily) := f.parameters.map (·.key)

abbrev DeclarationFamilies := Std.HashMap String DeclarationFamily

/-- A literal nested invocation uses its defining file's lexical bindings. -/
structure TemplateScope where
  direct : DeclarationFamilies := {}
  definitions : Std.HashMap String DeclarationFamilies := {}

instance : Inhabited TemplateScope := ⟨{}⟩

instance : Coe DeclarationFamilies TemplateScope := ⟨fun direct => {direct}⟩

def TemplateScope.extend (s : TemplateScope) (defs : DeclarationFamilies) :=
  {s with direct := s.direct.union defs}

def TemplateScope.lookup? (s : TemplateScope) (name : String) : Option DeclarationFamily :=
  s.direct[name]?

/-- A caller-supplied token keeps its original scope even when
    forwarded by a template with a different lexical environment. -/
def TemplateScope.supplier? (origin : Option RowOrigin) (column : Nat) :=
  origin.bind fun row => (row.fragmentBinding? column).map (·.file) <|> row.module? column

@[inline] def TemplateScope.at? (s : TemplateScope) (root : String) (supplier : Option String) (name : String) :=
  let file := supplier.getD root
  if file == root then s.lookup? name else s.definitions[file]?.bind (·[name]?)

namespace DeclarationFamily

structure Capture where
  formal : String
  start : Nat
  stop : Nat
  supplied? : Option (String × LocalKey) := none
  binding : TemplateBinding

abbrev BookSource := Thunk (Except String Codes)

structure DefaultInput where
  key : String
  source : String
  captureIndex? : Option Nat

structure Use where
  name : String
  family : DeclarationFamily
  bindings : Substitution.Bindings
  keys : LocalKeys := {}
  values : Array Capture := #[]
  books : BookSource := Thunk.pure (.ok {})
  author? : Option ModuleSite := if family.assembly then some {file := family.file} else none
  omitted : List DefaultInput := []
  privateRoots : PrivateRoots := .pure {}

end DeclarationFamily

end Vive.Surface.Frame
