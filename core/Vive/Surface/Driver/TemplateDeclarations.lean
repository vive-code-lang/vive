-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.FrameFacts
import Vive.Source.Headers
import Vive.Source.Headers.Render
import Vive.Surface.Driver.FrameSignature
import Vive.Surface.Frame.Family.Projection
import Vive.Surface.Frame.Family.Render

namespace Vive.Surface.Driver.TemplateDeclarations
open Lean

structure ColumnChoice where
  key : String
  spelling : String
  header : Nat
  input? : Option (String × String)
  deriving BEq

/-- Match marked names and exact operand spellings against one header. -/
abbrev ColumnMatches := Array String → Array String → Array (String × ColumnChoice)

structure ColumnResolver where
  parameter : String → Bool
  field : Option String → String → String × Bool
  tupleOnly : Bool := false

structure Scope where
  parent : Nat := 0
  /-- Site of the containing fragment or generated worker. -/
  body? : Option Nat := none
  assembly := false
  visible := true
  /-- An enclosing static arm can exclude one of the issuing rows. -/
  filtered := false
  expansions : Array StepUse := #[]
  exits : Array StepUse := #[]
  indent : Nat
  bindings : Frame.Substitution.Bindings
  selector : String := ""
  site : Nat := 0
  /-- Read each control in the enclosing scope, before its own bindings. -/
  test? : Thunk (Option Bool) := .pure none
  /-- Earlier arm with the same test and no intervening static bindings. -/
  sameArm? : Option Nat := none
  predicate? : Thunk (Option Expr) := .pure none
  bounds? : Thunk (Option (Nat × Nat)) := .pure none
  alternatives : List Frame.Family := []
  fixed : Thunk Frame.Substitution.Bindings := .pure {}
  /-- Possible column schemas inside a projection. -/
  fields? : Option (List (List String)) := none
  rows? : Option (Array (Array String)) := none
  dependency : String := ""
  literalList : Bool := false
  reviewHeader? : Option (Thunk (Option String)) := none
  collections : List (String × Array (Array String)) := []
  definitions : Array (String × String) := #[]
  loops : List Frame.Family := []
  /-- Alternative scalar rows by header depth, starting at the outermost loop. -/
  scalarRows : List (Nat × Frame.Family) := []
  selected? : Option ColumnMatches := none
  /-- Original positions of the extra names issued by this header.
      A supplied tuple with no additional names has an empty map. -/
  aliases? : Option (Array Nat) := none
  /-- Columns hidden by this fragment's inputs can still supply
      unclaimed holes in a helper expanded in the row. -/
  inherited? : Option (Array String → Array (String × ColumnChoice)) := none
  tuple? : Option (String × Nat) := none

def holeNames (term : String) : Array String := Id.run do
  unless term.contains '{' do return #[]
  let .ok ts := lex "" term 1 | return #[]
  let mut names := #[]
  for i in [:ts.size] do
    if Frame.Template.hole ts i then
      let key := ts[i+1]!.text
      -- A plain Boolean hole can read a protected column.
      names := names.push (if Frame.Family.inputName key then key else "`" ++ key ++ "`")
  return names

instance : Inhabited Scope := ⟨{indent := 0,bindings := {}}⟩

structure Sibling where
  after : Nat
  catalog : Bool
  deferredFields : Bool
  scope : Thunk Frame.Family.Scope
  columns : Thunk (List String)
  labels? : Thunk (Option (Array String))
  inputs : List String
  group : Nat
  read : Thunk Frame.CodeProjection.Prefix → Option Frame.CodeProjection.Prefix

private structure Siblings where
  catalog : Thunk Frame.CodeProjection.Prefix := .pure {}
  book : Thunk Frame.CodeProjection.Prefix := catalog
  definite : Std.HashMap (String × Bool) Sibling := {}
  possible : List (String × String × Bool × Thunk (List Sibling)) := []

private def Sibling.product (d : Sibling) := !d.catalog && !d.deferredFields

structure GuardCall where
  site : Nat
  callee? : Option ExpansionTarget := none
  inputs : List String
  row? : Option Json := none
  exit? : Option Json := none
  workerSite? : Option Nat := none

private inductive Clause where
  | enter (group : Nat) (op : String) (range : Bool)
  | bind (group : Nat) (key input : String)
  | call (use : GuardCall)

structure Scopes where
  words : Std.HashMap Nat (List (Nat × String × String)) := {}
  groups : Array Scope := #[]
  sites : Array Nat := #[]
  issued : Thunk Siblings := .pure {}
  guards : Std.HashSet String := {}
  rebound : Std.HashSet String := {}
  calls : List GuardCall := []
  clauses : List (Nat × Clause) := []
  products? : Option (Array String) := none
  /-- Original row suppliers before guard review removes unused inputs. -/
  sourceRows? : Option (Array Scope) := none

/-- A child reuses the parent's prepared imports and active invocation.
    Sibling uses share the lexical scopes of the parent's body rows. -/
structure IssuedCall where
  use : Frame.DeclarationFamily.Use
  scopes := Thunk.mk fun _ => use.rows
  site? : Option Frame.ExpandedRow := none
  headers : Array Frame.ExpandedRow := #[]
  pad : String := "  "

structure Invocation extends IssuedCall where
  prepared : Frame.FamilyPass.Prepared
  active : Frame.FamilyFragment.Active
  /-- Static inputs that a nested initializer can read through the call. -/
  inputHeaders? : Option (Array Frame.ExpandedRow) := none
  openValues : Frame.Substitution.Bindings := {}

/-- Walk a nested invocation only when its statement columns are fixed.
    Paths are shared with earlier calls until a consumer requests rows. -/
structure CallStep where
  target : String × Nat
  line : Nat
  columns : List Nat
  deriving BEq, Hashable

/-- A direct nameof input relates each emitted name to one ordinal. -/
abbrev NameInput := String × Array (String × Nat)
/-- One operand of an open control. The equality and its polarity are
    only needed when an omitted argument consumes a computed word. -/
abbrev TestedInput := String × Option (Thunk (Option (Nat × Bool)))
structure CallPath where
  root : Frame.DeclarationFamily
  /-- Reissues start in the public binding scope inherited by every child. -/
  initial : Thunk (Option Invocation)
  call? : Thunk (Option Invocation)
  marked? : Option (Thunk (Option Invocation)) := none
  /-- Preserve original tests when the same column has open and fixed rows. -/
  guarded? : Option (Thunk (Option Invocation)) := none
  guardedInput? : Option (Thunk (Option Invocation)) := none
  /-- Private addresses for open statement cells retain their fixed siblings. -/
  symbolic? : Option (Thunk (Option Invocation)) := none
  used : Std.HashSet String := {}
  /-- Public inputs read by open controls along this call path. -/
  tests : List TestedInput := []
  /-- Protected local words consumed by a later omitted argument. -/
  defaultWords : List (String × Option NameInput) := []
  /-- The projected syntax defaults can be overridden at the public call. -/
  optional := false
  steps : List CallStep := []
  /-- Syntax inputs fixed by the iteration being projected. -/
  operators : Frame.Substitution.Bindings := {}
  /-- Replay the same lexical steps with a different public assignment. -/
  issueFrom : Invocation → Option Invocation := some
  /-- Calls to the same column can supply differently ordered catalogs. -/
  issuer? : Option ((String × Nat) × List CallStep) := none
  multiple : Bool := false

def CallPath.closed (path : CallPath) := path.used.isEmpty

def CallPath.selected (path : CallPath) := path.issuer?.isSome

/-- Use the substitution reader so a quoted literal does not look like
    a template input of the same name. -/
private def readInputs (fragment : Option Frame.LocalRow) (keys : Frame.Substitution.Bindings)
    (used : Std.HashSet String) (text : String) :=
  if keys.isEmpty then used else if Identifier.valid text then
    keys[text]?.elim used used.insert
  else
    let row := Frame.Substitution.scan text keys 0 0 ⟨"",{number := 0,fragment}⟩
    row.origin.changes.foldl (init := used) fun found e =>
      found.insert ((row.text.drop e.start).take e.inserted)

def mentions := readInputs none

/-- The substitution reader resolves a quoted private word through
    its live local mark, even if the declaration used bare letters. -/
private def CallPath.inputs (path : CallPath) (site : Nat) (keys : Frame.Substitution.Bindings)
    (used : Std.HashSet String) (text : String) :=
  let scope := if !text.contains '`' then none else path.call?.get.map fun c =>
    {source := text,keys := (c.use.atLine site c.scopes.get).keys : Frame.LocalRow}
  readInputs scope keys used text

private def formalKey (f : Frame.DeclarationFamily) (keys : Frame.LocalKeys) (key : String) :=
  let name := if keys.contains key then key else
    (f.parameters.find? fun p => Frame.Family.roleKey p.key == Frame.Family.roleKey key).elim key (·.key)
  keys.getD name {}

/-- Preserve the supplying operands when a static capture gets a private
    name. A compound expression may carry a role after its first token. -/
private def controlRoles (u : Frame.DeclarationFamily.Use) (site? : Option Frame.ExpandedRow)
    (supplied : (String × Nat) × Frame.OperandUse → Bool := fun _ => false) :=
  let keys := u.values.foldl (init := u.keys) fun keys v =>
    if !(v.binding matches .constant) then keys else
    let uses : List ((String × Nat) × Frame.OperandUse) := match site?, v.supplied? with
      | none, _ =>
        if v.formal.front == '{' then [] else [(u.family.definitionId,Frame.OperandUse.supplied v.formal)]
      | _, some (_,key) => key.parameters.flatMap Prod.snd
      | some r, none =>
        let start := v.start+1
        let source := r.origin.token start
        let offsets := r.origin.inputOffsets source start (v.stop-v.start)
        source.operandUses r.origin start ++ offsets.flatMap fun i =>
          (r.origin.token (start+i)).operandUses r.origin (start+i)
    if uses.isEmpty then keys else
    let role := keys.getD v.formal {}
    keys.insert v.formal {role with parameters := [(0,uses.eraseDups)]}
  -- A default can select a preceding capture through another
  -- syntax default. Preserve each component and its suppliers.
  let keys := if site?.isNone then keys else u.omitted.foldl (init := keys) fun ks d =>
    let role := ks.getD d.key {}
    let parameters := role.parameters.map fun (offset,uses) =>
      let expand := fun (item : (String × Nat) × Frame.OperandUse) =>
        match item.2 with
        | .selected (some name) =>
          if item.1 == u.family.definitionId then
            -- Only public operands can reopen a conditional. Adding the
            -- intervening roles would redirect a lexical column read.
            item :: ((formalKey u.family ks name).parameters.flatMap Prod.snd).filter supplied
          else [item]
        | _ => [item]
      (offset,(uses.flatMap expand).eraseDups)
    ks.insert d.key {role with parameters}
  {u with keys}

private def openRoles (params : Array Frame.TemplateFormal) (bindings : Frame.Substitution.Bindings)
    (open_ : Frame.TemplateFormal → Bool) : Frame.Substitution.Bindings :=
  params.foldl (init := {}) fun keys p =>
    if (p.input matches .capture .constant) || open_ p then
      let name := bindings.getD p.key p.key
      keys.insert name name
    else keys

/-- Keep captures private while binding a representative call. -/
def declarationCaptures (f : Frame.DeclarationFamily) (symbolic := false) :=
  f.parameters.filterMap fun p =>
    let input := if symbolic && !p.input.captured then .capture .constant else p.input
    if let .capture binding := input then
      some {formal := p.key,start := 0,stop := 0,binding : Frame.DeclarationFamily.Capture} else none

/-- Issue the written inputs and private captures from one declaration. -/
private def representativeUse (u : Frame.DeclarationFamily.Use) (supplied : Frame.Substitution.Bindings) :=
  let keys : Frame.LocalKeys := supplied.fold (init := {}) fun m key _ => m.insert key {}
  ({u with keys} : Frame.DeclarationFamily.Use).scoped u.family.firstLine {root := 0}

def inputSpellings (keys : Frame.Substitution.Bindings) (key slot : String) :=
  let n := Frame.Family.roleKey key
  ((keys.insert key slot).insert n slot).insert ("`" ++ n ++ "`") slot

def CallPath.start (f : Frame.DeclarationFamily) (name : String)
    (templates : Thunk (Std.HashMap String Frame.DeclarationFamilies)) : CallPath := Id.run do
  let mut defaults := []
  let mut required : Frame.Substitution.Bindings := {}
  for p in f.parameters do
    if p.input.captured then continue
    if let some text := p.default? then
      defaults := (⟨p.key,text,none⟩ : Frame.DeclarationFamily.DefaultInput) :: defaults
    else required := required.insert p.key ("{" ++ Frame.Family.unbraced p.key ++ "}")
  -- Defaults can forward earlier inputs. Walk those dependencies only
  -- when the body consumes the receiving slot.
  let keys : Frame.Substitution.Bindings := f.parameters.foldl (init := {}) fun m p =>
    if p.input.captured && !(p.input matches .capture .constant) then m else
      inputSpellings m p.key p.key
  let used := if keys.isEmpty then {} else f.body.foldl (mentions keys) {}
  let used := defaults.foldl (init := used) fun s p =>
    if s.contains p.key then mentions keys s p.source else s
  -- An omission and an open operand can contribute to the same price.
  let optional := defaults.any fun p => used.contains p.key
  let prepare : Bool → Bool → Thunk (Option Invocation) := fun open_ symbolic => templates.map fun defs =>
    -- A forwarding range can consume a slot without naming it.
    let omitted := if open_ then [] else defaults.reverse
    let required := if !open_ then required else defaults.foldl (init := required) fun m p =>
      m.insert p.key ("{" ++ Frame.Family.unbraced p.key ++ "}")
    let values := declarationCaptures f symbolic
    let bindings : Frame.Substitution.Bindings :=
      if omitted.isEmpty && !open_ then required.fold (init := {}) fun m key _ => m.insert key key
      else required.insertMany (values.toList.map fun v => (v.formal,v.formal))
    let use := controlRoles (representativeUse {name,family := f,bindings,values,omitted} required) none
    let use := if omitted.isEmpty then use else use.completed
    let families := {direct := defs.getD f.file {},definitions := defs : Frame.TemplateScope}
    let openValues := openRoles f.parameters use.bindings fun p => required.contains p.key
    let openValues := if !symbolic then openValues else required.fold (init := openValues) fun m key _ =>
      m.insert (use.bindings.getD key key) key
    some {use,openValues,prepared := {families,expanded := true,rows := #[],books := use.books},
          active := Frame.FamilyFragment.Active.enter {root := 0} ⟨"",{number := f.firstLine}⟩ use}
  let marked? := if required.isEmpty && defaults.isEmpty then none else some (prepare true false)
  let call? := prepare false false
  let symbolic? := if used.isEmpty then none else some (if marked?.isNone then call? else prepare true true)
  return {root := f,initial := call?,call?,marked?,symbolic?,used,optional}

/-- A braced column can carry a place's private address through the
    root. Only a syntax operand or static word can vary its spelling. -/
private def suppliedRole (splices : Bool) (root : Frame.DeclarationFamily) (role : (String × Nat) × Frame.OperandUse) :=
  let name? := match role.2 with
    | .supplied name => some name
    | .selected name? => name?
    | .assembly | .malformed _ => none
  role.1 == root.definitionId && root.parameters.any fun p =>
    (!p.input.captured || !splices && p.input matches .capture .constant) &&
    name?.all (fun key => Frame.Family.roleKey p.key == Frame.Family.roleKey key)

def suppliedOperand (root : Frame.DeclarationFamily) (role : (String × Nat) × Frame.OperandUse) :=
  suppliedRole false root role

private def Invocation.supplied (c : Invocation) (root : Frame.DeclarationFamily) (key : String) :=
  (formalKey c.use.family c.use.keys key).parameters.any fun entry =>
    entry.2.any (suppliedOperand root)

private def suppliedTokenRole (splices : Bool) (root : Frame.DeclarationFamily) (sites : Array Frame.RowOrigin) (t : Token) :=
  let site := t.toSite
  let row := sites[site.sourceLine-1]!
  -- A captured assignment can inherit the source site of a different
  -- argument on its separator. Its value comes from the initializer.
  if t.text == ":=" && row.fragment.any (fun r => Frame.FamilyDirective.invokes r.source.toSubstring) then false else
  ((row.token site.sourceColumn).operandUses row site.sourceColumn).any (suppliedRole splices root)

def suppliedToken (root : Frame.DeclarationFamily) (sites : Array Frame.RowOrigin) (t : Token) :=
  suppliedTokenRole false root sites t

/-- An override can reach a renamed formal through several helpers. -/
def CallPath.supplied (path : CallPath) (key : String) : Bool :=
  if path.steps.isEmpty then
    path.root.parameters.any fun p =>
      (path.used.contains p.key || p.input matches .capture .constant) &&
      Frame.Family.roleKey p.key == Frame.Family.roleKey key
  else path.call?.get.any fun c => c.supplied path.root key

def Invocation.constant (node : Invocation) (v : Frame.DeclarationFamily.Capture) :=
  (v.binding matches .constant) && !node.openValues.contains (node.use.bindings.getD v.formal v.formal)

/-- A concrete assignment binds all captures. In symbolic review,
    a supplied constant keeps its private slot until a caller binds it. -/
private def Invocation.capturedCall (c : Invocation) (root? : Option Frame.DeclarationFamily) : IssuedCall :=
  let bindings := c.site?.elim #[] fun site =>
    let values := c.use.values.filter fun v =>
      c.constant v && !root?.any (fun f => c.supplied f v.formal)
    values.map (Frame.FamilyFragment.captured site (Frame.FamilyFragment.captureInputs c.use))
  {c.toIssuedCall with headers := c.inputHeaders?.getD c.headers ++ bindings}

def Invocation.withConstants (c : Invocation) (root : Frame.DeclarationFamily) :=
  c.capturedCall (some root)

def Invocation.inputCall (c : Invocation) := c.capturedCall none

/-- Bind a helper's static words in the column that supplied them.
    The expression retains the caller's roles. Reads of its result
    must see this row's value instead of the union of all row roles. -/
def Invocation.guardedCall (c : Invocation) : IssuedCall := Id.run do
  let call := {c.toIssuedCall with headers := c.inputHeaders?.getD c.headers}
  let some site := c.site? | return call
  let values := c.use.values.filter (fun v => v.binding matches .constant)
  if values.isEmpty then return call
  let assignments := values.map (Frame.FamilyFragment.captured site (Frame.FamilyFragment.captureInputs c.use))
  let keys := values.foldl (init := c.use.keys) fun keys v =>
    let slot := keys.getD v.formal {}
    keys.insert v.formal {slot with parameters := []}
  let use := {c.use with keys}
  return {call with headers := call.headers ++ assignments,use,scopes := Thunk.mk fun _ => use.rows}

private abbrev WordInputs := List (String × List String)

/-- Read a test or argument at its lexical site. A column shadows an
    input of the same name. A local word reads earlier bindings. -/
private def Scopes.readAt (s : Scopes) (path : CallPath) (site group : Nat) (names : Std.HashSet String) :
    List String × List (Nat × WordInputs) := Id.run do
  let mut inputs := names
  let mut i := group
  let mut site := site
  let mut bindings := []
  for _ in [:group+1] do
    if inputs.isEmpty then break
    let g := s.groups[i]!
    for (j,key,input) in s.words.getD i [] do
      if j < site && inputs.contains key then
        let uses := (path.inputs j g.bindings {} input).toList
        inputs := (inputs.erase key).insertMany uses
        bindings := (j,[(key,uses)]) :: bindings
    if i == 0 then break
    if g.literalList then
      if let some loop := g.loops.head? then
        let mut columns := []
        for key in loop.names, k in [:loop.names.size] do
          let name := Frame.Family.unbraced key
          if !inputs.contains name then continue
          inputs := inputs.erase name
          let keys := s.groups[g.parent]!.bindings
          let refs := if g.dependency.front != '[' then
              -- A named list can receive a control through its default.
              path.inputs g.site keys {} g.dependency
            else loop.rows.foldl (init := {}) fun used row =>
              path.inputs g.site keys used row[k]!
          unless refs.isEmpty do columns := (key,refs.toList) :: columns
        -- Every cell sees the environment before the header binds its columns.
        unless columns.isEmpty do
          inputs := inputs.insertMany (columns.flatMap Prod.snd)
          bindings := (g.site,columns) :: bindings
    site := g.site
    i := g.parent
  return (inputs.toList,bindings)

private def Scope.testedValue? (t : Scope) (input : String) (positive : Bool) : Option (Nat × Bool) := do
  let .binary op a b ← t.predicate?.get | none
  guard (op.text == "==" || op.text == "!=")
  match a,b with
  | .name x,.literal _ n | .literal _ n,.name x =>
    let key := if let .spelling name := x.role then name else x.text
    guard (!key.isEmpty && Frame.Family.roleKey key == Frame.Family.roleKey input)
    return (n,(op.text == "==") == positive)
  | _,_ => none

private def Scopes.testLines (s : Scopes) (path : CallPath) (test : Scope) (arms : List Nat) (assigned : Bool) :=
  let (inputs,words) := s.readAt path test.site test.parent (path.inputs test.site test.bindings {} test.selector)
  if assigned || !inputs.any path.supplied then (arms,words.map Prod.fst,[],[])
  else
    let mixed := path.multiple || !words.isEmpty && test.loops.any (·.rows.size > 1)
    let checks := inputs.map fun k =>
      let rebound := words.any fun (_,parts) => parts.any fun (key,_) =>
        Frame.Family.roleKey key == Frame.Family.roleKey k
      let value? := if rebound || !inputs.tail.isEmpty then none else
        some (Thunk.mk fun _ => test.testedValue? k (arms.length == 1))
      (k,value?)
    ([],[],(if mixed then words.map Prod.fst ++ arms else []),checks)

/-- Keep a fixed word with its prerequisite rows. An open word
    keeps its private slot and carries its supplying operands. Return its
    prerequisite sites too for an assignment that tests a specific row. -/
private def Scopes.arguments (s : Scopes) (path : CallPath) (line : Nat) (text : String) :
    List Nat × WordInputs × List Nat := Id.run do
  let some i := s.sites[line]? | return ([],[],[])
  let (inputs,words) := s.readAt path line i (path.inputs line s.groups[i]!.bindings {} text)
  if words.isEmpty then return ([],[],[])
  let mut sources := (inputs.filter path.supplied).map fun name => (name,[name])
  let mut fixed := []
  let mut open_ := []
  for (site,group) in words do
    let earlier := sources
    for (key,terms) in group do
      let refs := (terms.flatMap fun n => (earlier.lookup n).getD []).eraseDups
      sources := (Frame.Family.unbraced key,refs) :: sources
      if refs.isEmpty then fixed := site :: fixed
      else open_ := (key,refs) :: open_
  return (fixed,open_,if open_.isEmpty then [] else words.map Prod.fst)

private def Invocation.forward (c : Invocation) (arguments : WordInputs) :=
  if arguments.isEmpty then c else
  let sources := fun key =>
    if c.site?.isNone then [(c.use.family.definitionId,Frame.OperandUse.supplied key)]
    else (formalKey c.use.family c.use.keys key).parameters.flatMap Prod.snd
  let keys := arguments.foldl (init := c.use.keys) fun keys (key,inputs) =>
    let slot := keys.getD key {}
    keys.insert key {slot with parameters := [(0,(inputs.flatMap sources).eraseDups)]}
  let use := {c.use with keys}
  let openValues := arguments.foldl (init := c.openValues) fun m (key,_) =>
    let name := use.bindings.getD key key
    m.insert name name
  {c with use,openValues,scopes := Thunk.mk fun _ => use.rows}

/-- Return the test of either branch and the value that selects it. -/
def Scopes.arm? (s : Scopes) (i : Nat) : Option (Scope × Bool) := do
  let g := s.groups[i]!
  let yes := g.selector != "static else"
  let mut test := g
  if !yes then
    let mut prev := i-1
    for _ in [:i] do
      if s.groups[prev]!.parent == g.parent then break
      prev := s.groups[prev]!.parent
    test := s.groups[prev]!
  guard (Frame.FamilyDirective.control? test.selector.toSubstring == some "if")
  return (test,yes)

/-- Keep the controls that filter each literal column, in lexical order. -/
def Scopes.projection? (scopes : Thunk Scopes) (line : Nat) (loops : List Frame.Family)
    (allRows := false) (defaults := false) (conditions := false) (catalogs := false) (path? : Option CallPath := none)
    (assigned := false) : Option (List Nat × List Nat × List TestedInput) := do
  if loops.isEmpty && !conditions && !path?.any (fun p => p.optional || p.selected) then return ([],[],[])
  guard (loops.all fun l => (defaults || catalogs || l.argument?.isNone || path?.any fun p => !p.steps.isEmpty) &&
    (l.rows.size == 1 || (allRows && l.rows.size > 1)))
  let s := scopes.get
  let mut i := s.sites[line]?.getD 0
  let mut columns := []
  let mut bindings := []
  let mut mixed := []
  let mut tests := []
  for _ in [:i] do
    if i == 0 then break
    let g := s.groups[i]!
    if g.literalList || catalogs && g.rows?.isSome then columns := g.site :: columns
    else
      let (test,yes) ← s.arm? i
      let arms := if yes then [g.site] else [test.site,g.site]
      let (sites,locals,controls,open_) := path?.elim (arms,[],[],[]) fun path => s.testLines path test arms assigned
      tests := open_ ++ tests
      mixed := controls ++ mixed
      columns := sites ++ columns
      bindings := locals ++ bindings
    i := g.parent
  let ordered := if bindings.isEmpty then columns else (bindings ++ columns).eraseDups.mergeSort (· <= ·)
  return (ordered,mixed,tests)

def Scopes.columnLines? (scopes : Thunk Scopes) (line : Nat) (loops : List Frame.Family)
    (allRows := false) (defaults := false) (conditions := false) (catalogs := false)
    (path? : Option CallPath := none) : Option (List Nat) :=
  (Scopes.projection? scopes line loops allRows defaults conditions catalogs path?).map Prod.fst

/-- A bare static word can be read in quotes. Keep an independently
    bound quoted name when the scope supplies one. -/
def staticKeys (keys : Frame.Substitution.Bindings) :=
  keys.fold (init := keys) fun m name key =>
    if Identifier.valid name then m.insertIfNew ("`" ++ name ++ "`") key else m

/-- Keep one lazy map across repeated keyword and operand lookups. -/
@[noinline] def placeholders (f : Frame.DeclarationFamily) : Thunk Frame.Substitution.Bindings :=
  Thunk.mk fun _ => .ofList (f.names.toList.map fun key => (key,Frame.Family.unbraced key))

private def Scope.overlapsColumn (g : Scope) (key : String) :=
  g.loops.any (fun l => l.names.any fun n => Frame.Family.roleKey n == key)

/-- Keep the earlier static words read at this site. Walk toward the
    enclosing row so a later binding cannot enter an earlier test. -/
def Scopes.inputColumns (s : Scopes) (f : Frame.DeclarationFamily) (line : Nat)
    (columns : List Nat) (call? : Option (Frame.ExpandedRow × Frame.DeclarationFamily.Use) := none)
    (statement := true) : List Nat := Id.run do
  if line == 0 || s.words.isEmpty then return columns
  let mut group := s.sites[line]!
  let mut site := line
  -- A range can supply a static word through a capture or a syntax
  -- input. Match the actual private spelling chosen at the call.
  let mut needed : Std.HashSet String := {}
  if let some (r,u) := call? then
    if Vive.Text.hasPair r.text '.' then
      let selected := u.values.foldl (init := needed) fun m v =>
        if v.binding matches .constant then v.supplied?.elim m (fun arg => m.insert arg.1) else m
      -- A default, typed input or another range can read a word
      -- without spelling it in the statement body.
      let refs := Thunk.mk fun _ =>
        if !u.family.statements || !u.omitted.isEmpty || u.family.parameters.any (fun p => p.input matches .capture (.value (some _))) ||
            u.family.body.any (fun text => Vive.Text.hasPair text '.') then none else
        some (u.family.body.foldl (mentions (staticKeys (placeholders u.family).get)) {})
      let selected := u.family.parameters.foldl (init := selected) fun m p =>
        if (p.input matches .text) && refs.get.all (·.contains (Frame.Family.unbraced p.key)) then
          u.bindings[p.key]?.elim m m.insert else m
      needed := r.origin.caller.fold (init := needed) fun m key name =>
        if selected.contains name then m.insert (Frame.Family.unbraced key) else m
  let groups := s.sourceRows?.getD s.groups
  let mut source := if statement then (Frame.FamilyBody.group f.body site true).2 else ""
  let mut inputs := []
  for _ in [:group+1] do
    let g := groups[group]!
    let keys := staticKeys g.bindings
    needed := mentions keys needed source
    for (j,key,input) in s.words.getD group [] do
      if j ≥ site then continue
      -- A column and a later binding can exchange spellings at entry.
      -- Keep both origins when the test or body reads the other one.
      let name := Frame.Family.roleKey key
      if needed.contains key || f.statements &&
          (needed.contains name || needed.contains ("`" ++ name ++ "`")) then
        inputs := j :: inputs
        -- A bare word and a hole can have the same unbraced key.
        -- Keep both assignments for the statement binder to resolve.
        needed := mentions keys (if f.statements then needed else needed.erase key) input
    if group == 0 then break
    -- The paired test reads earlier static words before the else arm.
    site := if g.selector == "static else" && columns.contains g.site then
      (columns.reverse.find? (· < g.site)).getD g.site else g.site
    -- A statement column and an earlier hole can share a spelling.
    -- Keep both bindings so the lexical binder chooses at each use.
    if g.loops.length > groups[g.parent]!.loops.length then
      unless f.statements do
        for name in g.loops.head?.elim #[] (·.names) do
          needed := needed.erase (Frame.Family.unbraced name)
      source := g.dependency
    else source := (Frame.FamilyBody.group f.body site true).2
    group := g.parent
  return inputs.merge columns (· < ·)

/-- Project the original rows, retaining their private names and suppliers. -/
def IssuedCall.rows (call : IssuedCall) (columns : List Nat) (lines : Array Nat) :
    Except String (Array Frame.ExpandedRow) := do
  let u := call.use
  let scopes := call.scopes.get
  -- A row assignment rebinds the captured word's private slot. In
  -- headers the operand marks would turn that slot into a fresh hole.
  let written := Core.deferredIndex fun _ =>
    let op := fun (j : Nat) => Frame.FamilyDirective.control? u.family.body[j]!.toSubstring.trimLeft
    (columns.dropWhile (fun j => op j != some "for")).filterMap fun j => do
      guard (op j == some "let")
      let ts ← (u.family.selector j).2.toOption
      let (slot,_) ← (Frame.StaticWord.binder u.family.file ts 0).toOption
      return slot
  let localKeys := if columns.isEmpty then #[] else u.family.parameters.filterMap fun p =>
    if (p.input matches .capture .constant) && written.get.contains p.key then some p.key else none
  let expand := fun (slots : Array String) pad j =>
    let local_ := u.atLine j scopes
    let ks := slots.foldl (init := local_.keys) fun ks k =>
      ks.modify k fun key => {key with parameters := []}
    u.family.expandRow j local_.bindings pad ks u.privateRoots
      (indent := Frame.FamilyBody.padding u.family.body[j]!)
  let header := expand localKeys
  let expand := expand #[]
  -- Keep the value's lexical reads before the static word reduces.
  let initializer := fun (pad : String) (j : Nat) (row : Frame.ExpandedRow) =>
    let text := u.family.body[j]!
    let drop := Frame.FamilyBody.padding text + "static ".length
    Frame.Substitution.instantiate (row.origin.withChanges []) text drop (u.atLine j scopes).bindings pad
  let following := fun (j : Nat) (pad : String) (loop : Bool) =>
    let stop := if loop && !u.family.assembly then
        (columnHeader u.family.file u.family.firstLine u.family.body j (u.atLine j scopes).bindings.contains).1
      else Frame.FamilyBody.groupEnd u.family.body j 0 true
    (List.range' (j+1) (stop-j-1)).mapM (expand (pad ++ "  "))
  let mut rows := call.headers
  let mut pad := call.pad
  for j in columns do
    let op := Frame.FamilyDirective.control? u.family.body[j]!.toSubstring.trimLeft
    if op == some "let" then
      let row ← header pad j
      let value := initializer pad j row
      let tail := (← following j pad false).toArray
      rows := ((rows.push value ++ tail).push row) ++ tail
      continue
    if op == some "else" then
      -- Keep the other arm empty of reads. The statement expander
      -- pairs the two headers at the same indentation.
      rows := rows.push ⟨pad ++ "()",default⟩
      pad := pad.dropRight 2
    let loop := op == some "for" || op.isNone
    rows := rows.push (← header pad j) ++ (← following j pad loop).toArray
    pad := pad ++ "  "
  for j in lines do
    let row ← expand pad j
    if Frame.FamilyDirective.control? u.family.body[j]!.toSubstring.trimLeft == some "let" then
      rows := rows.push (initializer pad j row)
    else if lines.size == 1 && Frame.FamilyFragment.invokes row then
      let depth := Source.Rows.nesting row.text.toSubstring 0
      let tail := Frame.FamilyFragment.Invocation.following u.family.file (← following j pad false) depth
      rows := rows.push (Frame.FamilyFragment.Invocation.joined row tail)
    else rows := rows.push row
  return rows

private def Invocation.enter (parent : Invocation) (root : Frame.DeclarationFamily)
    (step : CallStep) (scopes : Thunk Scopes) (symbolic : Bool) (guarded := false) : Option Invocation := do
  let call := if guarded then parent.guardedCall else parent.toIssuedCall
  let rows ← (call.rows step.columns #[step.line]).toOption
  let r := rows.back!
  let use ← (Frame.FamilyFragment.resolve root.file parent.prepared r parent.active).toOption
  guard (use.family.definitionId == step.target)
  let use := if symbolic then controlRoles use (some r) (suppliedOperand root) else use
  let active := Frame.FamilyFragment.Active.enter parent.active r use
  let range := Vive.Text.hasPair r.text '.' || use.values.any fun v => v.start != v.stop && v.supplied?.isSome
  let prior := if step.line == 0 || (symbolic && !range) then step.columns else
    (scopes.get.inputColumns parent.use.family step.line step.columns (some (r,use))).eraseDups
  let inputs := if guarded then call else if symbolic then parent.withConstants root else parent.inputCall
  let headers := rows.pop
  let inputHeaders? := if prior != step.columns then (inputs.rows prior #[]).toOption
    else if inputs.headers.size != call.headers.size then
      some (inputs.headers ++ rows.extract call.headers.size (rows.size-1))
    -- A selected static word still supplies its lexical reads when
    -- the operand and statement projections share the same rows.
    else if parent.inputHeaders?.isSome || step.columns.any (fun j =>
        Frame.FamilyDirective.control? parent.use.family.body[j]!.toSubstring.trimLeft == some "let")
      then some headers else none
  let openValues := if parent.openValues.isEmpty then parent.openValues else Id.run do
    let mut keys := parent.openValues
    let mut copies : Frame.Substitution.Bindings := {}
    for v in use.values do
      unless v.binding matches .constant do continue
      let source := v.supplied?.elim ((r.text.drop v.start).take (v.stop-v.start)) Prod.fst
      let name := use.bindings.getD v.formal v.formal
      let input? := keys[source]?
      if input?.isNone && (mentions keys {} source).isEmpty then keys := keys.erase name
      else
        -- Two captures of one bare input in this invocation carry the
        -- same word. Their token sites still identify each supplier.
        let input := input?.getD name
        if input.startsWith Frame.privateStem then keys := keys.insert name input
        else
          let word := copies.getD input name
          copies := copies.insert input word
          keys := keys.insert name word
    return keys
  return {use,active,openValues,inputHeaders?,prepared := parent.prepared,site? := some r,headers,
          pad := Frame.FamilyFragment.indentation r : Invocation}

/-- Equal unindexed tuples from the same scope price the same reads.
    Keep their first occurrence. Leave scalar lists to compactCells. -/
private def compactTuples? (headers : Nat) (sites : Array Frame.RowOrigin) (ts : Array Token) : Option (Array Token) := do
  let mut first := 0
  let mut out := #[]
  for i in [2:ts.size] do
    let t := ts[i]!
    unless t.sourceLine ≤ headers && t.text == "[" && ts[i-1]!.text == "in" do continue
    guard (ts[i-2]!.text == ")" && ts[i+1]?.any (·.text == "("))
    let mut pos := i+1
    let mut seen : Std.HashMap (Array String) Nat := {}
    for _ in [pos:ts.size] do
      unless ts[pos]?.any (·.text == "(") do break
      let .ok (row,c) := Pass.finish Frame.Family.tableRow {path := "",tokens := ts,pos} | break
      unless c.pos == pos+2*row.size+1 do break
      if let some old := seen[row]? then
        let same := row.zipIdx.all fun (_,n) =>
          let a := ts[pos+2*n+1]!
          let b := ts[old+2*n+1]!
          let literal := fun (c : Token) => sites[c.sourceLine-1]!.token c.sourceColumn matches .literal
          a.text == b.text && literal a && literal b && Frame.sameScope sites a.toSite b.toSite
        if same then
          out := out ++ ts.extract first (pos-1)
          first := c.pos
      else seen := seen.insert row pos
      unless ts[c.pos]?.any (·.text == ",") do break
      pos := c.pos+1
  return if first == 0 then ts else out ++ ts.extract first ts.size

def Scopes.at? (g : Scopes) (i : Nat) := g.sites[i]?.map fun k => g.groups[k]!

def CallPath.enter (path : CallPath) (target : String × Nat) (scopes : Thunk Scopes) (line : Nat)
    (loops : List Frame.Family) (arguments := "")
    (supplier : String → Option String := fun _ => none) : Option CallPath := do
  let tests := line != 0
  let catalogs := path.closed
  let defaults := catalogs || path.optional || path.selected
  -- For a computed operand the binder can project a supplied list
  -- even when a static caller input leaves its cells unknown.
  let computed := Thunk.mk fun _ => arguments.contains '{' &&
    (lex path.root.file arguments 1).toOption.any Frame.Logical.CodeScope.Formula.present
  let supplied := !path.closed && loops.any (·.argument?.isSome) && computed.get
  let fixedLoops := if supplied then loops.filter (·.argument?.isNone) else loops
  let (columns,mixed,controls) ← Scopes.projection? scopes line fixedLoops true defaults tests catalogs (some path)
  let (words,open_,slots) := if arguments.isEmpty then ([],[],[]) else scopes.get.arguments path line arguments
  -- Preserve the fixed words of an omitted argument without changing
  -- the caller's open substitutions for the explicit operands.
  let (fixed,_,implicitSites) := if path.defaultWords.isEmpty then ([],[],[]) else
    scopes.get.arguments path line (" ".intercalate (path.defaultWords.map Prod.fst))
  let words := fixed ++ words
  let columns := if words.isEmpty then columns else (words ++ columns).eraseDups.mergeSort (· <= ·)
  let multiple := path.multiple || loops.any (·.rows.size > 1)
  let step := {target,line,columns : CallStep}
  let steps := step :: path.steps
  let issuer? := if columns.isEmpty && open_.isEmpty && path.defaultWords.isEmpty then path.issuer? else some (path.root.definitionId,steps)
  let root := path.root
  let next := fun (guarded : Bool) (cols : List Nat) (p : Invocation) =>
    let node := if guarded then p else p.forward open_
    node.enter root {step with columns := cols} scopes true guarded
  let call? := path.call?.map (·.bind (next false columns))
  -- A computed name and its guard need the same prerequisites, even
  -- when the caller replaces an optional column.
  let controlled := !(mixed.isEmpty && slots.isEmpty)
  let cols := if controlled then (mixed ++ slots ++ columns).eraseDups.mergeSort (· <= ·) else columns
  let marked? := path.marked?.map fun node =>
    let tested := multiple && controlled && computed.get
    node.map (·.bind (next tested (if tested then cols else columns)))
  -- A later helper can test a forwarded column. Use the original
  -- roles on each cell instead of assigning every cell the same supplier.
  let (guarded?,guardedInput?) :=
    if mixed.isEmpty && path.guarded?.isNone && !(multiple && !open_.isEmpty) then (none,none)
    else
      let advance := fun (seed : Thunk (Option Invocation)) => seed.map (·.bind (next true cols))
      (some (advance (path.guarded?.getD path.call?)), (path.guardedInput? <|> path.marked?).map advance)
  let project := fun (assigned : Bool) => do
    -- Reissue the original words and conditions under a bound ordinal.
    let owner? := if assigned then some path else none
    let (cols,_,_) ← Scopes.projection? scopes line fixedLoops true defaults tests catalogs owner? assigned
    let cols := if !assigned then cols else
      (cols ++ words ++ slots ++ implicitSites).eraseDups.mergeSort (· <= ·)
    let rows := if !multiple then [] else cols.filterMap fun j => do
      let scope ← scopes.get.at? (j+1)
      guard (scope.site == j)
      return (j, ← (← scope.reviewHeader?).get)
    return (cols,rows)
  let projection := Thunk.mk fun _ => project false
  let issue := fun (assigned : Bool) (p : Invocation) => do
    let (cols,rows) ← if assigned then project true else projection.get
    let body := rows.foldl (fun body (j,text) => body.set! j text) p.use.family.body
    let p := if rows.isEmpty then p else
      let family := {p.use.family with body, literal := ⟨_,rfl⟩, selectors := ⟨_,rfl⟩}
      {p with use := {p.use with family}}
    p.enter root {step with columns := cols} scopes false
  let prior := path.issueFrom
  let issueFrom := fun (first : Invocation) => (prior first).bind (issue first.site?.isSome)
  let symbolic? := path.symbolic?.map (·.map (·.bind (issue false)))
  let tests := controls.foldr (fun (key,check) earlier =>
    (supplier key).elim earlier fun slot => (slot,check) :: earlier) path.tests
  return {path with tests,steps,issuer?,multiple,call?,marked?,guarded?,guardedInput?,symbolic?,issueFrom}

/-- Resolve a spelling supplied by an open column with the original
    target and row indices. No invocation cache shares that assignment. -/
def CallPath.reinvoke (path : CallPath) (root : Invocation) (args : List String)
    (ambient? : Option Frame.ExpandedRow := none) (fixed? : Option String := none) (captured := false) :
    Option Invocation := do
  let file := path.root.file
  let args := if path.operators.isEmpty then args else
    (path.root.parameters.toList.zip args).map fun (p,arg) => path.operators.getD p.key arg
  let pad := ambient?.elim "  " fun h => Frame.FamilyFragment.indentation h ++ "  "
  let text := pad ++ "expand " ++ root.use.name ++ "(" ++ String.intercalate "," args ++ ")"
  let row := Frame.ExpandedRow.mk text {number := path.root.firstLine}
  let prev : Frame.FamilyFragment.Active := {root := 0}
  let use ← (Frame.FamilyFragment.resolve file root.prepared row prev).toOption
  guard (use.family.definitionId == path.root.definitionId)
  let active := Frame.FamilyFragment.Active.enter prev row use
  let openValues := fixed?.elim {} fun key =>
    let slots := openRoles use.family.parameters use.bindings fun p =>
      !p.input.captured && p.key != key && !path.operators.contains p.key
    if captured then slots.erase (use.bindings.getD key key) else slots
  let site? := if captured then some row else none
  path.issueFrom {use,active,site?,openValues,prepared := root.prepared,pad,headers := ambient?.toList.toArray}

/-- Project the statement headers alone when no captured value is needed. -/
def CallPath.reissue (path : CallPath) (root : Invocation) (args : List String)
    (ambient? : Option Frame.ExpandedRow := none) : Option IssuedCall :=
  (path.reinvoke root args ambient?).map (·.toIssuedCall)

/-- A different or unresolved target still needs open review. -/
def CallPath.issue (path : CallPath) (allRows := false) : Option IssuedCall :=
  if path.multiple && !allRows then none else path.call?.get.map (·.toIssuedCall)

abbrev CellAlternatives := Std.HashMap (Nat × Nat) (List Token)

/-- Plain literal keys fresh on this call path differ only in the
    selected cell. Bind one of them and retain the other suppliers.
    Keys shared with a binder or another list must be bound separately. -/
private def compactCells (headers : Nat) (sites : Array Frame.RowOrigin) (raw : Array Token) (sameOnly : Bool) :
    Array Token × CellAlternatives := Id.run do
  if headers == 0 then return (raw,{})
  if sameOnly then
    if let some tuples := compactTuples? headers sites raw then return (tuples,{})
  let mut sameOnly := sameOnly
  let mut owner : Std.HashMap String Nat := {}
  let mut lists := #[]
  let mut from_ := 0
  for row in sites do
    for (k,v) in row.caller do
      if !sameOnly && v.contains '{' && !Frame.Family.bracedName v then sameOnly := true
      owner := (owner.insert (Frame.Family.roleKey k) 0).insert (Frame.Family.roleKey v) 0
    if let some frag := row.fragment then
      for k in frag.keys.keys do owner := owner.insert (Frame.Family.roleKey k) 0
  for i in [:raw.size] do
    if i < from_ then continue
    let t := raw[i]!
    -- A substituted name can join a literal to a marked local even
    -- after the invocation consumed the braces around the column.
    if let .composed marks := t.role then
      if !sameOnly && marks.any (fun (_,m) => m.width != t.text.length) then sameOnly := true
    -- A forwarded quote can keep adjacent pieces in separate tokens.
    -- Alternatives for the cell alone do not name the joined layout.
    if !sameOnly && Frame.Template.starts raw i &&
        Frame.Template.follows raw (Frame.Template.piece raw i "" id).1 then sameOnly := true
    -- Even identical cells can select different names through the
    -- leading ordinal in `static for i,key in ...`.
    if t.sourceLine ≤ headers && t.text == "[" && i ≥ 3 && raw[i-1]!.text == "in" &&
        ((raw[i-3]!.text matches "for" | "expand") ||
          i ≥ 5 && (raw[i-5]!.text matches "for" | "expand") &&
            Frame.Template.hole raw (i-4)) then
      let bare := raw[i-3]!.text matches "for" | "expand"
      let stride := if (sameOnly || !bare) && !raw[i+2]?.any (·.text == ",") then 1 else 2
      let mut stop := i+1
      let mut names := #[]
      for j in [i+1:raw.size] do
        let a := raw[j]!
        if j == stop then
          unless Vive.Identifier.valid (Frame.Family.roleKey a.operandName.text) true || Vive.Identifier.privateName a.text do break
          names := names.push a
          stop := j+stride
        else if a.text != "," then break
      let close := stop+1-stride
      if names.size > 1 && raw[close]?.any (·.text == "]") then
        lists := lists.push (i,stride,bare,names)
        from_ := close+1
        for n in names do
          let key := Frame.Family.roleKey n.operandName.text
          let plain := n.role matches .ordinary
          if plain && key == n.text && !key.startsWith Frame.privateStem then
            owner := owner.insert key (if owner.getD key i == i then i else 0)
          else owner := (owner.insert key 0).insert n.text 0
        continue
    owner := owner.insert (Frame.Family.roleKey t.operandName.text) 0
  let mut keep := #[]
  let mut first := 0
  let mut choices : CellAlternatives := {}
  for (i,stride,bare,names) in lists do
    -- An initializer records distinct words in first-use order. Removing
    -- another occurrence of the same fresh literal in the same scope
    -- preserves that order even when two columns form one name.
    if sameOnly || !bare then
      let mut seen : Std.HashMap String Site := {}
      for j in [:names.size] do
        let t := names[j]!
        unless owner.getD t.text 0 == i do continue
        unless sites[t.sourceLine-1]!.token t.sourceColumn matches .literal do continue
        if let some site := seen[t.text]? then
          unless Frame.sameScope sites site t.toSite do continue
          let stop := i+stride*j+2
          if first < stop-stride then keep := keep ++ raw.extract first (stop-stride)
          first := stop
        else seen := seen.insert t.text t.toSite
      continue
    let mut start := 0
    for j in [:names.size+1] do
      if names[j]?.any (fun n => owner.getD n.text 0 == i) then continue
      if j > start+1 then
        let t := names[start]!
        choices := choices.insert (t.sourceLine,t.sourceColumn) (names.extract start j).toList
        keep := keep ++ raw.extract first (i+stride*start+2)
        first := i+stride*(j-1)+2
      start := j+1
  return (if first == 0 then raw else keep ++ raw.extract first raw.size,choices)

/-- Keep each joined token's position and the operands it consumed when
    reviewing declarations. Other callers need only the resulting names. -/
private def foldSuffixes (ts : Array Token) (review : Bool) (name : Nat → Nat → Option String) :
    Array Token × List (Nat × Array Token) := Id.run do
  let mut start := 0
  let mut out := #[]
  let mut amounts := []
  for i in [1:ts.size] do
    if i ≤ start || !Frame.Logical.CodeScope.Formula.opener ts i || !Frame.Template.adjacent ts (i-1) then continue
    let stop := Frame.Logical.Calls.through ts.size (fun j => ts[j]!.text != "}") (i+1)
    let some last := ts[stop]? | continue
    let some text := name i stop | continue
    let t := ts[i-1]!.through last
    out := (out ++ ts.extract start (i-1)).push {t with text}
    if review then amounts := (out.size-1,ts.extract (i+1) stop) :: amounts
    start := stop+1
  return (if start == 0 then ts else out ++ ts.extract start ts.size, amounts)

def computedSuffixes (ts : Array Token) (name : Nat → Nat → Option String) :=
  (foldSuffixes ts false name).1

/-- A computed suffix determines the decimal spelling. The leading
    input still determines which module supplies the selected name. -/
def computedInputs (codes : Frame.Codes) (keys : Frame.Substitution.Bindings) (input : String → Bool)
    (ts : Array Token) (review : Bool) : Array Token × List (Nat × Array Token) :=
  let resolved := if keys.isEmpty then ts else ts.mapIdx fun i t =>
    if Frame.RowBinding.literal #[] keys ts i t then t else Frame.RowBinding.token keys t
  foldSuffixes ts review fun i stop => do
    let head := ts[i-1]!.text
    guard (head.contains '{' || Identifier.valid head || input head)
    let tail := match Frame.Logical.CodeScope.Formula.splice codes resolved i with
      | .ok (.join digits _) => digits
      | _ =>
        let terms := (ts.extract (i+1) stop).toList.map fun t => Frame.Family.unbraced t.text
        "{(" ++ String.join terms ++ ")}"
    let root := !(i > 1 && [".","::"].contains ts[i-2]!.text)
    let part := if root && input head && !head.contains '{' then "{" ++ head ++ "}" else head
    return part ++ tail

def computedNames (codes : Frame.Codes) (keys : Frame.Substitution.Bindings) (input : String → Bool)
    (ts : Array Token) : Array Token :=
  (computedInputs codes keys input ts false).1

private def Invocation.residualSlots (node : Invocation) : Thunk (Std.TreeMap String String) := Thunk.mk fun _ =>
    node.openValues.fold (init := ({} : Std.TreeMap String String)) fun (m : Std.TreeMap String String) key value =>
      if key.startsWith Frame.privateStem then m.insert (Frame.privateSymbol key) ("{" ++ Frame.Family.unbraced value ++ "}") else m

/-- Replace only live private static slots. Their addresses are prefix-free.
    The enclosing tokens and arithmetic operators keep their original sites. -/
def Invocation.residualTokens (node : Invocation) (ts : Array Token) : Array Token :=
  if node.openValues.isEmpty then ts else
  let slots := node.residualSlots
  ts.map fun t =>
    if !t.text.contains Identifier.privatePrefix.front then t else
    match t.text.splitOn Identifier.privatePrefix with
    | head :: parts =>
      let text := parts.foldl (init := head) fun word tail =>
        let part := Identifier.privatePrefix ++ tail
        match slots.get.getEntryLE? part with
        | some (mark,key) =>
          if !part.startsWith mark then word ++ part else
          word ++ key ++ part.drop mark.length
        | none => word ++ part
      {t with text}
    | [] => t

def issuedSpelling (file : String) (rows : Array Frame.ExpandedRow) (headers : Nat) (sameOnly := false)
    (books? : Option Frame.Codes := none) (open? : Option Invocation := none) (offer := false)
    (guarded? : Option Frame.DeclarationFamily := none) (picked? : Option String := none)
    (openRows := true) (predicates := false) :
    Except String (Array Frame.RowOrigin × Array Token × CellAlternatives × Array Token) := do
  let e := Frame.Expansion.pack rows
  let raw ← lex file e.source 1
  -- Under a guard only the same fresh literal can share a row.
  -- compactCells preserves indexed columns even for equal cells.
  let guarded := headers != 0 && rows.any fun r =>
    Frame.FamilyDirective.control? r.text.toSubstring.trimLeft == some "if"
  let (ts,choices) := compactCells headers e.sites (Frame.Logical.privateTokens e.sites raw) (sameOnly || guarded)
  let codes := books?.elim {} fun scope => Frame.CodeProjection.fragmentScope scope e
  -- An unguarded caller can still forward open syntax to a private test.
  let inputs := fun splices =>
    let issuer? := guarded? <|> if splices then open?.map (·.use.family) else none
    issuer?.map fun root => suppliedTokenRole splices root e.sites
  let varies? := inputs false
  -- Keep a selected local hole available to the row binder while
  -- other supplied cells and enclosing tests remain open.
  let mode := if offer then some (fun _ => false) else varies?
  let mode := mode.map fun supplied =>
    let copy? : Option (String → String) := open?.map fun node =>
      let keys := node.residualSlots
      fun k => keys.get.getD k k
    let slots := varies?.getD supplied
    let cells := picked?.elim slots fun name t => t.text != name && slots t
    ({supplied,cells,openRows,predicates,copy?,splice := (inputs true).getD (fun _ => false)} : Frame.Logical.Static.Offer)
  let ts := mode.elim ts fun view => Frame.Logical.inputCells ts view.cells
  let ts ← Frame.Logical.Static.expand none {sites := e.sites,codes} file ts mode
  let ts := Frame.Logical.renderedNames ts
  let resolved := if books?.isNone then ts else
    let ts := open?.elim ts fun node => node.residualTokens ts
    match Frame.Logical.CodeScope.resolve file codes ts with
    | .ok resolved => resolved
    | .error _ => computedNames codes {} (fun _ => false) (Frame.rowTemplate (Frame.selectPaths ts))
  return (e.sites,resolved,choices,ts)

def issuedCells (file : String) (rows : Array Frame.ExpandedRow) (headers : Nat) (sameOnly := false)
    (books? : Option Frame.Codes := none) :
    Except String (Array Frame.RowOrigin × Array Token × CellAlternatives) := do
  let (sites,ts,choices,_) ← issuedSpelling file rows headers sameOnly books?
  return (sites,ts,choices)

/-- Bind all the projected columns exactly as in a statement body. -/
def issuedTokens (file : String) (rows : Array Frame.ExpandedRow) (headers := 0) :
    Except String (Array Frame.RowOrigin × Array Token) := do
  let (sites,ts,_) ← issuedCells file rows headers true
  return (sites,ts)

def Scopes.declarations (g : Scopes) (f : Frame.DeclarationFamily) :=
  g.products?.elim f fun body => {f with body,literal := ⟨_,rfl⟩,selectors := ⟨_,rfl⟩}

def Scopes.earlier? (g : Scopes) (i : Nat) (name : String) :=
  (g.issued.get.definite[(name,false)]?).filter (·.after ≤ i)

def Scopes.catalogs (g : Scopes) (i : Nat) (data := false) :=
  (g.issued.get.definite.filter fun _ d => (d.catalog || data) && d.after ≤ i).keys.map Prod.fst

def Scopes.active (g : Scopes) := g.groups[0]?.any fun s => s.body?.isSome && s.visible


def marker (key : String) := "{" ++ Frame.Family.unbraced key ++ "}"

/-- The lexical spellings that can bind a private column. -/
def roleSpellings (formal : String) : List String :=
  let key := Frame.Family.roleKey formal
  let quote := "`" ++ key ++ "`"
  [key,quote,marker key,marker quote]

/-- A caller column can supply a hole even when the formal is bare.
    Leave its literal spelling separate from the local ordinal. -/
private def guardInputs (columns inputs : Frame.Substitution.Bindings) (holes : Bool) :=
  if !holes then inputs else
  inputs.fold (init := inputs) fun env key value =>
    let env := if key.front == '{' then env else env.insert (marker key) value
    if key.front != '`' then env else
    let plain := Frame.Family.roleKey key
    if columns.contains plain then env else env.insert (marker plain) value

private def guardValue (file : String) (ts : Array Token) (books : Frame.DeclarationFamily.BookSource)
    (env : Frame.Substitution.Bindings) : Option Bool :=
  match Frame.FamilyDirective.readTokens file ts env books none #[] with
  | .ok (.rows _ value) => value
  | _ => none

/-- A later public column can take an earlier hole's spelling. Fix the
    arm only if the column's value leaves that condition unchanged. -/
def guardChoice (file : String) (g : Scope) (inputs : Frame.Substitution.Bindings)
    (ts : Array Token) (books : Frame.DeclarationFamily.BookSource := .pure (.ok {})) :
    Frame.Substitution.Bindings × (Frame.Substitution.Bindings → Option Bool) :=
  let holes := ts.any (·.text.contains '{')
  let fixed := (guardInputs g.bindings inputs holes).insertMany g.fixed.get.toList
  let read := guardValue file ts books
  let aliases := if !holes || g.loops.tail.isEmpty then [] else g.loops.zipIdx.flatMap fun (l,i) =>
    l.names.toList.flatMap fun key =>
      let hole := marker key
      if i == 0 || !ts.any (fun t => !(t.text.splitOn hole).tail.isEmpty) then [] else
      let later := g.loops.take i
      if later.any (·.names.contains key) then [] else
      let picks := g.selected?.elim #[] fun select => select #[key] #[]
      later.zipIdx.flatMap fun (inner,n) =>
        inner.names.toList.zipIdx.filterMap fun (slot,j) =>
          let supplied := slot.front == '{' && (Frame.Family.explicit? inputs (Frame.Family.unbraced slot)).isSome
          let tuple := picks.any fun (name,c) =>
            name == key && c.header+n == g.loops.length && c.key == slot
          if inputs.contains slot || key.front == '{' && (supplied || tuple) then some (key,inner,j)
          else none
  if aliases.isEmpty then (fixed,read) else
  -- Compare the possible inner values once, outside the ordinal loop.
  let common : Option Bool := do
    let (target,_,_) ← aliases.head?
    -- Matching a later binder exactly can expose the caller's marked
    -- column. Its value is independent of either local row.
    guard (target.front == '{')
    let mut prior := none
    for (key,inner,j) in aliases do
      guard (key == target && inner.argument?.isNone && !inner.rows.isEmpty)
      for row in inner.rows do
        let value ← read (fixed.insert key row[j]!)
        guard (prior.all (· == value))
        prior := some value
    prior
  (fixed,fun env => common.filter fun value => read env == some value)

/-- A protected input that is never substituted leaves the same
    letters in the header available as a private column. -/
def CallPath.fixedSyntax (path : CallPath) :=
  if path.closed then true else
  let keys := path.used.toList
  if !keys.all Frame.Family.bracedName then false else
  let bound : Frame.Substitution.Bindings := .ofList (keys.map fun k => (k,k))
  path.root.body.all (fun s => (mentions bound {} s).isEmpty)

def ambientCell (slot : String) :=
  Identifier.appendComponent (Frame.privateStem ++ "open_") (Frame.Family.roleKey slot)

/-- An unresolved caller column has a private, length-delimited name.
    Mark its origin before the binder joins it to another name. -/
def ambientHeader (line : Nat) (labels slots : List String) : Frame.ExpandedRow :=
  let cells := slots.map ambientCell
  let tuple := fun (items : List String) => if let [name] := items then name else
    "(" ++ ",".intercalate items ++ ")"
  let text := "  static for " ++ tuple labels ++ " in [" ++ tuple cells ++ "]"
  let keys := cells.map fun k => (k,{marks := [(0,{width := k.length})] : Frame.LocalKey})
  let origin : Frame.RowOrigin := {number := line,fragment := some {source := text,keys := .ofList keys}}
  Frame.Substitution.instantiate origin text 0 (.ofList (cells.map fun key => (key,key)))

/-- An unclaimed hole in a supplied list can come from the caller's
    enclosing column. Bind that column symbolically to keep the
    selected values of its other cells. -/
def CallPath.ambient? (path : CallPath) (headers : Array Frame.ExpandedRow) : Option (IssuedCall × List String) := do
  let params := path.root.parameters.toList.filter fun p => !p.input.captured
  guard (!params.isEmpty)
  let free := (headers.flatMap fun h => holeNames h.text).toList.eraseDups.filter fun name =>
    Frame.Family.inputName name && !(Frame.Family.roleKey name).startsWith Frame.privateStem &&
      !path.used.contains (marker name)
  guard (!free.isEmpty)
  let labels := free.map marker
  let slots := free.map (marker ∘ Frame.Family.roleKey)
  let header := ambientHeader path.root.firstLine labels slots
  let inputs := (params.map (·.key)).zip (free.map Frame.Family.roleKey)
  let args := path.root.parameters.toList.map fun p =>
    (inputs.lookup p.key).getD (Frame.Family.roleKey p.key)
  guard path.call?.get.isSome
  let root ← path.initial.get
  let node ← path.reinvoke root args (some header)
  return (node.inputCall,slots)

/-- Reissue one public input along the bound path. Other syntax inputs
    and captured constants stay open. Selections from the caller's
    column share one symbolic cell across all occurrences. -/
def CallPath.roleCalls (path : CallPath)
    (direct ambient : String → List String) : Array Invocation := Id.run do
  let params := path.root.parameters.toList
  let open_ := params.filterMap fun p =>
    if p.input.captured || !path.used.contains p.key then none else some p.key
  if open_.isEmpty then return #[]
  let some first := path.initial.get | return #[]
  let bind := fun key actual header =>
    let args := params.map fun p =>
      if p.key == key then actual else if p.input.captured then p.key else marker p.key
    path.reinvoke first args header (some key)
  let mut calls := #[]
  for key in open_ do
    for actual in direct key do
      if let some call := bind key actual none then calls := calls.push call
  for key in open_ do
    let label := Frame.Family.roleKey key
    let slot := marker label
    for role in ambient key do
      let name := Frame.Family.roleKey role
      let header := ambientHeader path.root.firstLine [role] [slot]
      -- A braced caller operand can select this exact protected column.
      for actual in ([name,"`" ++ name ++ "`",role]).eraseDups do
        let some call := bind key actual (some header) | continue
        calls := calls.push {call with openValues := call.openValues.insert (ambientCell slot) label}
  return calls

/-- Restore the symbolic names after the binder consumes its literal cells. -/
def ambientToken (slots : List String) (t : Token) :=
  if slots.isEmpty then t else
  let text := slots.foldl (fun s n => s.replace (Frame.privateSymbol (ambientCell n)) n) t.text
  {t with text}

private def Scope.guardValues (s : Scope) (issue? : Option ColumnResolver) (parameters : Array Frame.TemplateFormal)
    (inputs fixed : Frame.Substitution.Bindings) (term : String) :=
  -- Exact columns outrank aliases. Unknown cells still occupy their
  -- slots, so a fixed input cannot stand in for a varying column.
  let slots := s.loops.foldl (init := fixed) fun names l =>
    l.names.foldl (init := names) fun names key =>
      -- A forwarded bare operand can still read a caller column. An
      -- exact hole bound by this loop keeps the loop's own cell.
      let renamed := key.front != '{' && issue?.any fun c =>
        let (source,argument) := c.field none key
        argument && Frame.Family.roleKey source != Frame.Family.roleKey key &&
          parameters.any (fun p => p.key == key && !p.input.captured)
      if renamed then names.insert key key else names.insertIfNew key key
  -- Static captures and their holes name the same private slot. Only
  -- the occupying column can supply its value while that slot is live.
  let inputs := if s.loops.isEmpty || !term.contains '{' then inputs else
    parameters.foldl (init := inputs) fun args p =>
      if !(p.input matches .capture .constant) || !s.loops.any (·.names.contains p.key) then args else
      let value := slots[p.key]!
      let mixed := (roleSpellings p.key).any (fun key => slots[key]?.any (· != value))
      args.insert p.key (if mixed then p.key else value)
  let env := (guardInputs {} inputs (term.contains '{')).insertMany slots.toList
  if !term.contains '{' && !term.contains '`' then env else
  s.loops.foldl (init := env) fun env l => l.names.foldl (init := env) fun env key =>
    let name := Frame.Family.roleKey key
    let hole := marker name
    let quoted := "`" ++ name ++ "`"
    let ordinary := inputs.contains hole || inputs.contains name
    let protected_ := inputs.contains quoted || inputs.contains (marker quoted)
    let value? := slots[hole]? <|> slots[name]? <|>
      if protected_ then none else slots[quoted]?.map (slots.getD (marker quoted))
    let env := if ordinary then env else value?.elim env (env.insert hole)
    if inputs.contains quoted || inputs.contains name || term.contains '{' then env else
      (slots[quoted]? <|> slots[name]?).elim env (env.insert quoted)

def Scope.column? (s : Scope) (name : String) : Option (List String) :=
  s.loops.findSome? fun loop => do
    let i ← loop.names.findIdx? (fun key => Frame.Family.unbraced key == name)
    return loop.rows.toList.filterMap (·[i]?)

private def declarationRows (rows : Array String) (site : Nat) (nominal : Bool) :=
  let margin := Frame.FamilyBody.padding rows[site]!
  let end_ := if nominal then Frame.FamilyBody.nextStart rows
      (fun s => Frame.FamilyBody.content s && Frame.FamilyBody.padding s ≤ margin) (site+1)
    else Frame.FamilyBody.groupEnd rows site
  rows.extract site end_

private def expression (tokens : Array Token) : String := Id.run do
  let mut out := ""
  let mut space := false
  let mut typeEnd := 0
  for h : i in [:tokens.size] do
    let t := tokens[i]
    if t.text == "<eof>" then break
    -- A gap before '<' changes an application into a comparison.
    if t.text == "<" && i >= typeEnd then
      typeEnd := (templateApplication? tokens i).getD i
    if space && i >= typeEnd && ![".", "::", ")", "]", ",", "..", "..="].contains t.text then out := out.push ' '
    out := out ++ number.decimal t.text
    space := ![".", "::", "(", "[", "..", "..=", "!", "~"].contains t.text
  return out

/-- Only a bare binder has two interchangeable spellings. -/
private def namePattern (bound : String → Bool) (key : String) :=
  let bare := Frame.Family.unbraced key
  if key.endsWith "}" && bound bare && !bound key then bare else key

/-- A loop can forward a caller-supplied catalog through a literal row. -/
structure Collection where
  scope : Frame.Family.Scope
  name : String
  argument : Bool

abbrev Catalogs := List Frame.Family → String → Bool → List Collection

/-- A bound component can constrain its value and its relation to
    earlier bound components. Free components have no test. -/
abbrev SlotRule := List (String × String) → String → Bool

private def matchPieces (parts : List (String × String)) (name : String)
    (known : List (String × String)) (rules? : Option (Std.HashMap String SlotRule) := none) : Bool :=
  match parts with
  | [] => name.isEmpty
  | (key,sep) :: tail =>
    if let some value := known.lookup key then
      let part := value ++ sep
      name.startsWith part && matchPieces tail (name.drop part.length) known rules?
    else
    let rule? := rules?.bind (·.get? key)
    if tail.isEmpty then name.endsWith sep &&
      rule?.all (fun test => test known (name.dropRight sep.length)) else Id.run do
      let remaining := tail.countP (·.1 == key)
      -- An independent free slot can absorb any extra letters up
      -- to a later separator. Bound words must try the other splits.
      let nextKey := tail.head!.1
      let free := remaining == 0 && (known.lookup nextKey).isNone && !tail.tail.any (·.1 == nextKey) &&
        rule?.isNone && !rules?.any (·.contains nextKey)
      for width in [:(name.length - sep.length) / (remaining + 1) + 1] do
        let rest := name.drop width
        if !rest.startsWith sep || !rule?.all (fun test => test known (name.take width)) then continue
        let next := if remaining == 0 && rule?.isNone then known else (key,name.take width) :: known
        let fits := matchPieces tail (rest.drop sep.length) next rules?
        if fits || free then return fits
      return false

/-- Keep each valid split of a matched name, even when a slot contains
    its own separator. Ordinary syntax needs no further filtering. -/
def slotFilter? (key : String) (rule : String → Option SlotRule) : Option (String → Bool) :=
  let parts := key.splitOn "}"
  if let [head,right] := parts then
    let slot := (head.dropWhile (· != '{')).push '}'
    (rule slot).map fun test =>
      let left := head.takeWhile (· != '{')
      let right := right.takeWhile (· != '{')
      let width := left.length
      if right.isEmpty then fun name => name.startsWith left && test [] (name.drop width) else
      let suffix := right.length
      fun name =>
        if !name.startsWith left then false else
        let tail := name.drop width
        tail.endsWith right && test [] (tail.dropRight suffix)
  else
    let keys := parts.dropLast.map fun p => (p.dropWhile (· != '{')).push '}'
    let rules := Std.HashMap.ofList (keys.filterMap fun k => (rule k).map (k,·))
    if rules.isEmpty then none else
    let left := key.takeWhile (· != '{')
    let columns := keys.zip (parts.tail.map fun p => p.takeWhile (· != '{'))
    some fun n => n.startsWith left && matchPieces columns (n.drop left.length) [] (some rules)


/-- An unresolved amount contributes one decimal suffix, even if the
    expression contains further input holes. -/
def amountPattern (key : String) :=
  if !key.endsWith ")}" then key else
    let tail := (key.splitOn "{(").getLast!
    if tail == key then key else key.dropRight tail.length ++ ")}"

/-- Keep the fixed ends of a composed selector such as `Size_{tag}`. -/
def choices (key : String) (names : Unit → Array String) : Array String :=
  if !key.contains '{' then #[key] else
  let key := amountPattern key
  let left := key.takeWhile (· != '{')
  let parts := key.splitOn "}"
  let right := parts.getLast!
  let candidates := if left.isEmpty && right.isEmpty then names () else
    (names ()).filter fun n => n.startsWith left && n.endsWith right
  let candidates := if key.endsWith ")}" then
    candidates.filter fun n =>
      if parts.length > 2 then n.back.isDigit else
      let digits := n.drop left.length
      digits.toNat?.any fun k => k < UInt64.size && digits == toString k
    else candidates
  if parts.length ≤ 2 then candidates else
  let slot := (parts.head!.drop left.length).push '}'
  let literal := key.replace slot ""
  if !literal.contains '{' then candidates.filter fun n =>
    let width := (n.length - literal.length) / (parts.length - 1)
    key.replace slot ((n.drop left.length).take width) == n
  else
    let keys := parts.dropLast.map fun p => p.dropWhile (· != '{')
    let literals := parts.tail.map fun p => p.takeWhile (· != '{')
    if keys.eraseDups.length != keys.length then
      let columns := keys.zip literals
      candidates.filter fun n => matchPieces columns (n.drop left.length) []
    else
    let middle := literals.dropLast.filter (!·.isEmpty)
    if middle.isEmpty then candidates else candidates.filter fun n => Id.run do
      let mut rest := (n.drop left.length).dropRight right.length
      for part in middle do
        let first :: _ :: _ := rest.splitOn part | return false
        rest := rest.drop (first.length + part.length)
      return true

/-- Both statement iterations select rows for the same input review. -/
def control? (row : Substring) :=
  Frame.FamilyDirective.control? row <|>
    if Frame.FamilyDirective.keyword? row == some "expand" then some "for" else none

private def composedWord (word literal : String) :=
  word.contains '{' && !(choices word fun _ => #[literal]).isEmpty

def suppliedWord (bound : String → Bool) (literal word : String) :=
  bound word || composedWord word literal

def kindWord (row : Substring) := (row.takeWhile fun c => !c.isWhitespace && c != ':').toString

/-- A supplied command, or either of its words alone, can start a
    statement iteration. The row reader still checks the whole head. -/
def continuedHead (row : Substring) (bound : String → Bool) :=
  let first := kindWord row
  if first == "static" then
    (Frame.FamilyDirective.keyword? row).all (fun op => op == "{" || bound op)
  else suppliedWord bound "static" first &&
    let next := (row.drop first.length).trimLeft
    let op := kindWord next
    next.isEmpty || op == "for" || op == "expand" ||
      suppliedWord bound "for" op || composedWord op "expand"

/-- A row can supply a dotted table name or a catalog selection.
    Preserve holes in either path until the consuming worker is known. -/
def selectorAt (ts : Array Token) (i : Nat) : String × Option String × Nat :=
  let root := ts[i]!.text
  if let some r := Frame.CodeLabel.written? root ts (i+1) 2 then
    (r.family,some r.member,i+1+r.extra)
  else if ts[i+1]?.any (·.text == ".") then
    let (name,extra) := Frame.Logical.signatureAt ts i
    (name.text,none,i+1+extra)
  else (Source.labelName root,none,i+1)

private def cell : Parse String := do
  let cursor ← get
  if let some (last,word) := Frame.Family.openNumber? cursor
      (fun t => Frame.Family.placeCell t.text || Frame.Family.bracedName t.text) then
    modify fun c => {c with pos := c.pos+last+1}
    return word.text
  let (name,label?,_) := selectorAt cursor.tokens cursor.pos
  if name.contains '{' || label?.any (·.contains '{') then
    Frame.DeclarationFamily.textual else Frame.Family.rowValue

private structure WrittenLoop where
  tupleKey? : Option String
  binders : Frame.Family.Binders
  cursor : Cursor
  product : Bool
  literal? : Option (Array (Array String))
  input : String
  selector : String
  scalar? : Option Frame.Family.Binders

def literalRows (arity : Nat) (c : Cursor) :=
  (Pass.finish (Frame.Family.readLiteral cell arity <* expect "<eof>") c).toOption.map (·.1)

/-- A public operand can replace a collection or a whole tuple inside
    it. Give each value column a distinct slot when reissuing that row. -/
private def rowOffers (input : String) (width : Nat) : List (String × String) := Id.run do
  unless input.contains '{' do return []
  let whole := input.front != '['
  let slots ← if whole then pure [input] else do
    let .ok ts := lex "" ((input.drop 1).dropRight 1) 1 | return []
    let .ok (rows,_) := Pass.finish (Frame.Family.tableLine cell <* expect "<eof>")
      {path := "",tokens := Frame.rowTemplate ts} | return []
    pure (rows.toList.filterMap fun (_,r) => if let #[k] := r then some k else none)
  return (slots.filter Frame.Family.bracedName).eraseDups.map fun key =>
    let fields := (List.range width).map fun i =>
      "`" ++ marker (Identifier.appendComponent (ambientCell key) (toString i)) ++ "`"
    let row := if width == 1 then fields.head! else "(" ++ ",".intercalate fields ++ ")"
    (key,if whole then "[" ++ row ++ "]" else row)

/-- An explicit header hole can read the bare or protected formal.
    Keep the formal key for replacements in the original invocation. -/
private def collection? (bindings : Frame.Substitution.Bindings) (key : String) :=
  let read := fun k => bindings[k]?.map (k, ·)
  read key <|> if key.front != '{' then none else
    let name := Frame.Family.unbraced key
    read name <|> read ("`" ++ name ++ "`")

/-- Replacing a tuple in a written list leaves its ordinal intact. -/
def Invocation.indexedTuples (node : Invocation) (loops : List Frame.Family) :=
  loops.foldl (init := node) fun call l => Id.run do
    let .common _ (some _) := l.sites | return call
    let some (key,list) := l.argument?.bind (collection? call.use.bindings) | return call
    unless l.names.size > 2 && list.front == '[' do return call
    let slots := rowOffers list (l.names.size-1)
    if slots.isEmpty then return call
    let value := Frame.Substitution.text list (.ofList slots)
    let use := {call.use with bindings := call.use.bindings.insert key value}
    return {call with use,scopes := Thunk.mk fun _ => use.rows}

private structure HeaderKeys where
  roles : String → List String
  names : List String
  cells : Thunk (List String)
  rows : List (String × String)

/-- A public input can change names at each forwarded column. Read
    its supplier at the written header, including continuation lines. -/
private def Invocation.headerKeys (node : Invocation) (receiver : Array Frame.ExpandedRow := #[]) : HeaderKeys := Id.run do
  let body := (node.headers.map fun row => row.origin.fragment.elim row.text (·.source)) ++ receiver.map (·.text)
  let headers := node.headers ++ receiver
  let mut terminal := []
  let mut mapped : Std.HashMap String (List String) := {}
  let mut names := []
  let mut nested := []
  let mut rows := []
  for i in [:body.size] do
    let row := body[i]!.toSubstring.trimLeft
    unless control? row == some "for" || continuedHead row headers[i]!.origin.caller.contains do continue
    let (_,.ok tokens) := columnHeader "" 1 body i headers[i]!.origin.caller.contains | continue
    let splice := tokens[1]?.any (·.text == "expand")
    let .ok (head,rest) := Pass.finish (Frame.Family.loopHead true splice) {path := "",tokens} | continue
    -- A literal in the receiver can select an earlier column by
    -- its quoted spelling or through a column supplied by the caller.
    if i ≥ node.headers.size then
      for cell in ((literalRows head.fields.size rest).getD #[]).flatMap id do
        if Identifier.valid (Source.memberName cell) then terminal := cell :: terminal
      let site := rest.tokenAt.toSite
      if let .bound key _ _ := headers[site.sourceLine-1]!.origin.token site.sourceColumn then
        if let some (_,input) := collection? node.use.bindings key then rows := rowOffers input head.fields.size ++ rows
      continue
    if !names.isEmpty then nested := (head.fields.size,rest) :: nested
    names := head.names.toList ++ names
    let caller := headers[i]!.origin.caller
    for label in head.names do
      let name := Frame.Family.roleKey label
      for role in roleSpellings name do
        let some actual := caller[role]? | continue
        mapped := mapped.insert actual (name :: mapped.getD actual [])
  let offers := fun key => (mapped.getD (marker key) []).reverse.eraseDups.flatMap roleSpellings
  let usable := fun (xs : List String) =>
    ((xs.map Frame.Family.roleKey).filter fun k => k != "_" && Frame.Family.inputName k).eraseDups
  -- An earlier column can name one of the cells in a later list.
  let values := Thunk.mk fun _ => usable <| nested.flatMap fun (arity,c) =>
    ((literalRows arity c).getD #[]).flatMap id |>.toList
  let values := if terminal.isEmpty then values else values.map fun vs =>
    (vs ++ terminal.reverse).eraseDups
  return ⟨offers,usable names,values,rows⟩

def Invocation.columnRoles (node : Invocation) := node.headerKeys.roles

private def listArgument (path name : String) : Option Cursor := do
  let raw ← (lex path name 1).toOption
  -- Re-lexing an argument list drops the roles of substituted
  -- quotes. Join adjacent pieces before reading its cells.
  let tokens := if !name.contains '`' then Frame.rowTemplate raw else
    let parts := raw.map fun t =>
      if t.text.front == '`' then {t with role := .composed default} else t
    (Frame.rowTemplate parts).map Frame.Logical.renderedName
  return {path,tokens}

private def literalTuples? (c : Cursor) : Option (Nat × Array (Array String)) := do
  let tokens := c.tokens
  guard (tokens[tokens.size-2]?.any (·.text == "]"))
  let tokens := tokens.pop.pop.push tokens.back!
  let (row,_) ← (Pass.finish (expect "[" *> Frame.Family.tableRow cell) {c with tokens}).toOption
  guard (row.size > 1)
  return (row.size, ← literalRows row.size c)

private def tupleWidth (c : Cursor) (operand : String → Option Collection) : Option Nat := do
  let width := fun cursor => (literalTuples? cursor).map Prod.fst
  if c.tokenAt.text == "[" then width c else
    let arg ← operand (expression (c.tokens.extract c.pos c.tokens.size))
    if arg.name.front == '[' then width (← listArgument c.path arg.name) else
      let .table t ← arg.scope.codes.namedRows? arg.name | none
      guard (t.width > 1)
      return t.width

private def writtenLoop (path : String) (original : Array Token) (bound : String → Bool)
    (operand : String → Option Collection := fun _ => none)
    (publicName : String → Bool := fun _ => false) : Option WrittenLoop := do
  let pos ← iterationSeparator? original bound
  let op := original[1]!.text
  let mark := original[pos]!
  let supplied := original[0]!.text != "static" || !(op matches "for" | "expand") || mark.text != "in"
  let fields := (original.extract 2 pos).push {mark with text := "in"}
  let head := fun tokens =>
    (Pass.finish (Frame.Family.binders true (written := true) <* expect "in") {path,tokens}).toOption.map Prod.fst
  -- Composed binders are checked after substitution. Keep their written keys.
  let read := fun fields => head fields <|> head (fields.map fun t => if t.text.contains '{' then
    {t with text := "_",role := .privateWord t.text} else t)
  let b ← read fields
  -- A single syntax input can supply the whole tuple. Its fields
  -- determine how many cells to read from each row.
  let tuple? : Option Frame.Family.Binders := do
    guard (!b.tuple && b.fields.size == 1)
    let key := b.fields[0]!
    guard (bound key || bound (Frame.Family.unbraced key))
    let value ← ((operand key).map (·.name)).filter (·.front == '(')
    let ts ← (lex path value 1).toOption
    let names ← read ((Frame.rowTemplate ts).pop.push {mark with text := "in"})
    return {names with index? := b.index?}
  let tokens := original
  let c : Cursor := {path,tokens,pos := pos+1}
  -- Consume the same opening as the checker. The root itself may still
  -- contain parts supplied by a future caller.
  let stop := tokens.size-4
  let product := c.pos < stop && tokens[stop]!.text == "(" &&
    (Pass.finish Frame.Family.opened {c with pos := stop}).toOption.any (·.1)
  let tokens := if product then (tokens.extract 0 stop).push tokens.back! else tokens
  let c := {c with tokens}
  -- An override may name any position. Give each column a distinct
  -- pattern for matching holes, but report the written input name.
  let written := b
  let variable? : Option Frame.Family.Binders := do
    guard (!b.tuple && b.fields.size == 1 && publicName b.fields[0]!)
    let width ← tupleWidth c operand <|> tuple?.map (·.fields.size)
    let name := Frame.Family.roleKey b.fields[0]!
    let fields := (Array.range width).map fun i => marker (name ++ "." ++ toString i)
    return {b with fields,tuple := true}
  let tuple? := variable? <|> tuple?
  let tupleKey? := tuple?.map fun _ => b.fields[0]!
  let b := tuple?.getD b
  let arity := b.fields.size
  let literal? := literalRows arity c
  let input := match literal? with
    | none => expression (tokens.extract c.pos tokens.size)
    | some rows =>
      let cells := rows.toList.map fun row => " ".intercalate row.toList
      "[" ++ (if arity == 1 then " " else ", ").intercalate cells ++ "]"
  let names := " ".intercalate (if variable?.isSome then written else b).fields.toList
  let names := if b.tuple && arity == 1 then "(" ++ names ++ ")" else names
  let selector := if supplied then expression (selectorTokens original original bound) else
    "static " ++ op ++ " " ++ b.index?.elim "" (· ++ ", ") ++ names ++ " in " ++ input ++
      (if product then "(..)" else "")
  let scalar? := variable?.map fun _ => written
  return ⟨tupleKey?,b,c,product,literal?,input,selector,scalar?⟩

/-- Resolve whole supplied pairs before projecting a member. Bind the
    remaining columns to independent private slots for partial pairs. -/
private def tupleCalls (path : CallPath) (node : Invocation) (offers : String → List String) : Array Invocation := Id.run do
  let params := path.root.parameters.toList
  let roles := params.filterMap fun p =>
    if p.input.captured || !path.used.contains p.key then none else
    let names := offers p.key
    if names.isEmpty then none else some (p.key,names)
  if roles.length < 2 then return #[]
  let some root := path.initial.get | return #[]
  let mut calls := #[]
  let mut seen : Std.HashSet (List (String × String) × List String) := {}
  for (_,source) in node.use.bindings.toList do
    if source.front != '[' then continue
    let .ok ts := lex "" source 1 | continue
    let some (_,entries) := literalTuples? {path := "",tokens := Frame.rowTemplate ts} | continue
    for cells in entries do
      let selected := roles.filterMap fun (key,spellings) =>
        let cell? := cells.find? spellings.contains <|>
          if cells.contains (marker key) then spellings.head? else none
        cell?.map fun cell => (key,Frame.Family.unbraced cell)
      let slots := selected.filterMap fun (key,_) =>
        if cells.contains (marker key) then some (marker key) else none
      if selected.length < 2 || seen.contains (selected,slots) then continue
      seen := seen.insert (selected,slots)
      let chosen : Frame.Substitution.Bindings := .ofList selected
      if !slots.isEmpty then
        let header := ambientHeader path.root.firstLine (slots.map Frame.Family.roleKey) slots
        let args := params.map fun p =>
          if p.input.captured then p.key else if slots.contains (marker p.key) then Frame.Family.roleKey p.key
          else chosen.getD p.key (marker p.key)
        if let some call := path.reinvoke root args (some header) (selected.head?.map Prod.fst) then
          let openValues := slots.foldl (init := call.openValues) fun acc slot =>
            acc.insert (ambientCell slot) (Frame.Family.unbraced slot)
          calls := calls.push {call with openValues}
      for (formal,value) in selected do
        for spelling in roleSpellings value do
          let args := params.map fun p =>
            if p.input.captured then p.key else if p.key == formal then spelling
            else chosen.getD p.key (marker p.key)
          let some offered := path.reinvoke root args none (some formal) | continue
          calls := calls.push offered
  return calls


/-- Reissue the lexical roles and the inner cells that an earlier
    column can replace. Carry unbound names as private slots. -/
def CallPath.listCalls (path : CallPath) (node : Invocation) (receiver : Array Frame.ExpandedRow) :
    Array Invocation := Id.run do
  let ⟨mapped,names,cells,rows⟩ := node.headerKeys receiver
  let values := cells.get
  let spellings := fun key => (roleSpellings key ++ mapped key).eraseDups
  let direct := fun key =>
    let supplied := rows.filterMap fun (k,row) => if k == marker key then some row else none
    -- A tuple already varies each column. A collection can name a
    -- static table, and a single cell can name an enclosing column.
    if !supplied.isEmpty && supplied.all (·.front == '(') then
      supplied.eraseDups
    else
      let tuples := (mapped key).map fun n => "(" ++ n ++ ")"
      (spellings key ++ names ++ values ++ tuples ++ supplied).eraseDups
  let ambient := fun key =>
    let label := ambientCell (marker (Frame.Family.roleKey key))
    marker ("`" ++ label ++ "`") :: spellings key
  let mut calls := path.roleCalls direct ambient ++ tupleCalls path node mapped
  -- A protected forward can retain its identity through an extra
  -- helper while the caller's cell names a later literal value.
  if values.isEmpty || path.steps.length < 2 then return calls
  let some root := path.initial.get | return calls
  let params := path.root.parameters.toList
  let cells := ",".intercalate values
  for p in params do
    if p.input.captured || !path.used.contains p.key then continue
    let key := Frame.Family.roleKey p.key
    let text := "  static for " ++ key ++ " in [" ++ cells ++ "]"
    let row := Frame.ExpandedRow.mk text {number := path.root.firstLine}
    let args := params.map fun k =>
      if k.key == p.key then key else if k.input.captured then k.key else marker k.key
    if let some call := path.reinvoke root args (some row) (some p.key) then
      calls := calls.push call
  return calls

/-- Preserve branch nesting and token adjacency, without comments or
    incidental spacing from the source file. -/
def projectedText (rows : Array String) : String := Id.run do
  let mut margins : List Nat := []
  let mut out := #[]
  let mut next := 0
  for i in [:rows.size] do
    if i < next then continue
    let row := rows[i]!
    unless Frame.FamilyBody.content row do continue
    let margin := Frame.FamilyBody.padding row
    margins := margins.dropWhile (· >= margin)
    let literal? := do
      guard (control? row.toSubstring.trimLeft == some "for")
      let (ts,stop) ← (Frame.StaticBlock.header "" rows i).toOption
      let loop ← writtenLoop "" (Frame.rowTemplate ts) (fun _ => true)
      guard loop.literal?.isSome
      return (loop.selector,stop)
    let text ← match literal? with
      | some (text,stop) => do next := stop; pure text
      | none => pure <| match lex "" row 1 with
        | .ok tokens => Frame.DeclarationFamily.tokenText {path := "",tokens} (tokens.size-1)
        | .error _ => row.trim
    out := out.push (String.mk (List.replicate (2*margins.length) ' ') ++ text)
    margins := margin :: margins
  return "\n".intercalate out.toList

/-- Two interpolations of one caller input must agree on its spelling. -/
private def selectedPart? (text name : String) : Option (String × String) := do
  let name := Frame.Family.roleKey name
  if !text.contains '{' then return (Frame.Family.roleKey text,name)
  let left := text.takeWhile (· != '{')
  let slot := ((text.drop left.length).takeWhile (· != '}')).push '}'
  let literal := text.replace slot ""
  if literal.contains '{' then
    let right := (text.splitOn "}").getLast!.length
    return ((text.drop left.length).dropRight right,(name.drop left.length).dropRight right)
  let width := (name.length - literal.length) / ((text.splitOn slot).length-1)
  return (Frame.Family.roleKey slot,(name.drop left.length).take width)

/-- Select one assignment for the whole requirement, even if its
    columns came from separate headers. -/
def Scope.matching? (g : Scope) (holes : Array String) (split := false)
    (exact : Array String := #[])
    (inherited : Frame.Substitution.Bindings := {}) : Option (List Frame.Family) := do
  let selected ← if inherited.isEmpty then g.selected?.map (· holes exact) else
    let own := g.selected?.elim #[] (· holes exact)
    let extra := g.inherited?.elim #[] (· holes)
    some (own ++ extra.filter fun (name,_) => inherited.contains name)
  let mut picks : Std.HashMap String (Array ColumnChoice) := {}
  for (name,choice) in selected do
    let old := if let some found := picks[name]? then found else
      if g.loops.any (·.names.contains name) then #[⟨name,"",0,none⟩] else #[]
    unless old.contains choice do picks := picks.insert name (old.push choice)
  guard (!picks.isEmpty)
  let columns := picks.toList.toArray
  let mut plans : Array (Array ColumnChoice) := #[#[]]
  for (alias,owners) in columns do
    plans := plans.flatMap fun plan => owners.filterMap fun owner => do
      for prev in plan, (name,_) in columns do
        if owner.header != 0 && prev.header == owner.header then
          guard ((prev.key == owner.key) == (Frame.Family.roleKey alias == Frame.Family.roleKey name))
          guard (prev.key != owner.key || prev.spelling == owner.spelling)
        if let (some (a,x),some (b,y)) := (prev.input?,owner.input?) then guard (a != b || x == y)
      return plan.push owner
  guard (!plans.isEmpty)
  -- Keep the caller's own spelling until its explicit operands are bound.
  let names := if inherited.isEmpty then columns.map (·.1) else
    columns.map fun (name,_) => inherited.getD name name
  -- A split assignment keeps original keys available for looking up suppliers.
  if let [loop] := (if split then [] else g.loops) then
    let indexes := plans.map fun plan => plan.map fun choice => loop.names.idxOf choice.key
    return [{names := loop.names ++ names,argument? := loop.argument?,
             rows := loop.rows.flatMap fun row => indexes.map fun order => row ++ order.map fun i => row[i]!}]
  let rows := plans.map fun plan => plan.map (·.key)
  return {names,rows} :: g.loops

/-- Reading the binder itself selects scalar rows and their own indexes. -/
def Scope.scalarRowsFor (g : Scope) (holes : Array String) : List Frame.Family :=
  g.scalarRows.foldl (init := g.loops) fun rows (i,row) =>
    if holes.contains (Frame.Family.unbraced row.names.back!) then rows.set (rows.length-i-1) row else rows

def Scope.select (g : Scope) (holes : Array String) (split := false)
    (inherited : Frame.Substitution.Bindings := {}) : List Frame.Family :=
  (g.matching? holes split #[] inherited).getD (g.scalarRowsFor holes)

def Scope.forTerm (g : Scope) (term : String) : List Frame.Family :=
  if g.selected?.isNone || !term.contains '{' then g.loops else g.select (holeNames term)

/-- Commit fixed aliases at the header. A schematic input selects only
    names consumed by one requirement. -/
private def ColumnResolver.issue (c : ColumnResolver) (g : Scope) (tuple? index? : Option String)
    (row : Frame.Family) : Frame.Family × Option ColumnMatches × Option (Array String → Array (String × ColumnChoice)) × Option (Array Nat) :=
  let fields := row.names.map fun key => c.field (if index? == some key then none else tuple?) key
  let loop := if tuple?.isNone then row else
    -- A statement can read a literal field beside an earlier input.
    -- Only anonymous fields and collisions need a separate slot.
    let first := g.loops.foldl (fun n l => n + l.names.size) 0
    let names := row.names.mapIdx fun i key =>
      if key == "_" || index? == some key then key else
      let name := if key.contains '{' || c.tupleOnly && !fields[i]!.2 then key else marker key
      if key.contains '.' || c.parameter name then marker (toString (first+i)) else name
    {names,rows := row.rows,argument? := row.argument?,sites := .common none index?}
  let fixed := Core.deferredIndex fun _ =>
    fields.filterMap fun (name,open_) => if open_ || name == "_" then none else some (Frame.Family.roleKey name)
  let prior := Core.deferredIndex fun _ => g.loops.foldl (init := ({} : Frame.Substitution.Bindings)) fun m l =>
    l.names.foldl (fun env n => env.insert n n) m
  let resolve := fun (hidden varying : Bool) (holes : Array String) (exact : Array String) => Id.run do
    let keys := holes ++ exact
    let mut picks := #[]
    for key in loop.names, (text,open_) in fields do
      if varying != open_ || key == "_" then continue
      -- A bare field also supplies an unclaimed hole in a value
      -- default. Keep a protected input's separate spelling.
      if !open_ && text == key &&
          (!c.tupleOnly || c.parameter (marker ("`" ++ Frame.Family.roleKey key ++ "`"))) then continue
      let names := if open_ then choices (if text.contains '{' then text else marker text) (fun _ => keys)
        else #[text]
      for name in names do
        unless Frame.Family.inputName (Frame.Family.unbraced name) do continue
        if open_ && fixed.get.contains (Frame.Family.roleKey name) then continue
        let choice : ColumnChoice := ⟨key,name,g.loops.length+1,if open_ then selectedPart? text name else none⟩
        -- A protected input can own {Book} while a column still
        -- supplies the unmarked Book from its exact position.
        if exact.contains name && !c.parameter name && !loop.names.contains name then
          picks := picks.push (name,choice)
        for (_,alias) in Frame.CodeProjection.selectedAliases prior.get key name name [] do
          if exact.contains name && !holes.contains (Frame.Family.unbraced alias) then continue
          if c.parameter alias != hidden || hidden && !holes.contains (Frame.Family.unbraced alias) ||
              loop.names.contains alias ||
              (Frame.Family.explicit? prior.get (Frame.Family.unbraced alias)).isSome then continue
          picks := picks.push (alias,choice)
    return picks
  let columns := resolve false false #[] #[]
  let slots := columns.map fun (_,choice) => loop.names.idxOf choice.key
  let aliases? := if tuple?.isSome || !slots.isEmpty then some slots else none
  let loop := if columns.isEmpty then loop else
    {names := loop.names ++ columns.map (·.1),argument? := loop.argument?, sites := .common none index?,
     rows := loop.rows.map fun row => row ++ slots.map fun i => row[i]!}
  let dynamic := fields.any (·.2)
  let inherited? := if c.tupleOnly then none else some fun names =>
    resolve true false names #[] ++ (if dynamic then resolve true true names #[] else #[])
  (loop, if dynamic then some (resolve false true) else none, inherited?, aliases?)

/-- Reissued spellings share the authored unindexed tuples. Drop
    repeated literals at the end and keep interior columns in place. -/
private def distinctHeader? (f : Frame.DeclarationFamily) (site : Nat) (c : Cursor)
    (rows : Array (Array String)) : Option String := do
  let ts := c.tokens
  let stride := 2 * (← rows[0]?).size + 2
  guard (ts.size == c.pos + rows.size * stride + 2 && ts[0]!.line == ts.back!.line)
  let mut seen : Std.HashMap (Array String) Nat := {}
  let mut first := 0
  let mut start := 1
  let mut rest := f.body[site]!.toSubstring
  let mut out := ""
  for row in rows, i in [:rows.size] do
    let pos := c.pos + i*stride
    let col := ts[pos]!.column
    if let some prior := seen[row]? then
      if row.zipIdx.all (fun (_,j) =>
          let word := ts[pos+2*j+2]!.text
          word == ts[prior+2*j+2]!.text &&
            !(word.contains '{' || f.names.contains word || f.locals.keys.contains word)) then
        if first == 0 then first := col
        continue
    else seen := seen.insert row pos
    if first != 0 then
      out := out ++ (rest.take (first-start)).toString ++ String.mk (List.replicate (col-first) ' ')
      rest := rest.drop (col-start)
      start := col
      first := 0
  if first != 0 then
    return out ++ (rest.take (first-start)).toString ++ (rest.drop (ts[ts.size-2]!.column-start)).toString
  guard (!out.isEmpty)
  return out ++ rest.toString

private def Scope.loop (g : Scope) (openNames : Thunk Frame.Substitution.Bindings) (publicName : String → Bool)
    (issue? : Option ColumnResolver) (f : Frame.DeclarationFamily) (tokens : Array Token)
    (catalog : String → Bool → Option Collection) (catalogs : Catalogs)
    (possible : String → Bool → List Collection) : Option (Scope × Bool) := do
  let path := f.file
  let operand := fun k => catalog k false
  let ⟨tupleKey?,b,c,product,literal?,input,selector,scalar?⟩ ← writtenLoop path tokens g.bindings.contains operand publicName
  let tokens := c.tokens
  let arity := b.fields.size
  let reviewHeader? := if !b.tuple || b.index?.isSome || product || tupleKey?.isSome then none else
    literal?.map fun rows => Thunk.mk fun _ => distinctHeader? f g.site c rows
  let g := tupleKey?.elim g fun key => {g with tuple? := some (Frame.Family.roleKey key,arity)}
  let rows := fun (scope : Frame.Family.Scope) (name : String) =>
    if !product && name.startsWith "[" then do
      literalRows arity (← listArgument path name)
    else (scope.boundRows name (b.tuple || arity > 1) arity product).toOption
  let forwarded := !g.loops.isEmpty &&
    let root := input.takeWhile (· != '.')
    g.loops.any fun loop => loop.names.contains root || loop.names.contains (Frame.Family.unbraced root)
  let target? := do
    guard (!forwarded)
    if input.front == '{' && (collection? g.bindings input).isSome then
      catalog input product
    else
      let (key,_) ← (Pass.finish (reference <* expect "<eof>") c).toOption
      catalog (if input.contains '`' then input else key.text) product
  let rows? := target?.bind fun c => rows c.scope c.name
  let dynamic := forwarded || input.contains '{' || target?.any (·.name.contains '{')
  -- A required collection has no sample. Preserve its public origin
  -- without treating the empty sample of a counted range as a list.
  let openRow := if literal?.isSome then false else if input.front == '[' then
    (tokens.extract c.pos tokens.size).any fun t => publicName t.text
    else !forwarded && publicName input
  let targets := if literal?.isSome || rows?.isSome || !dynamic then [] else catalogs g.loops input product
  let collections := targets.filterMap fun c => (rows c.scope c.name).map fun r =>
    let same := c.argument && targets.any fun other => !other.argument && other.name == c.name
    (if same then input ++ "=" ++ c.name else c.name,r)
  -- Each collection starts its own index and keeps its row tuples together.
  let choices := if collections.isEmpty then [b.family ((rows? <|> literal?).getD #[])]
    else collections.map fun (_,r) => b.family r
  let sources := if targets.isEmpty then target?.toList else targets
  -- A conditional or renamed sibling may replace the file collection.
  -- Its declaration already appears in the report. Follow its possible
  -- rows here to find the private declarations that the loop reads.
  let extras := sources.flatMap fun c => if c.argument then [] else possible c.name product
  let more := extras.map fun c => (rows c.scope c.name).map b.family
  let choices := choices ++ more.filterMap id
  let first ← choices.head?
  let alternatives := if choices.tail.isEmpty then [] else choices
  let namedList := target?.any (fun k => k.name.front == '[')
  let literalList := input.front == '[' || namedList
  let site? : Option Frame.CellSite := if namedList && !g.loops.isEmpty then some {toSite := c.tokens[c.pos]!.toSite} else none
  let loop := {first with
    sites := .common site? b.index?
    rows := choices.tail.foldl (fun acc l => acc ++ l.rows) first.rows
    argument? := if openRow || sources.any (·.argument) || more.any Option.isNone then some input else none}
  let bindings := loop.names.foldl (init := g.bindings) fun args n =>
    if n == "_" then args else args.insert n (Frame.Family.unbraced n)
  let span? := target?.filter fun t => Vive.Text.hasPair t.name '.' && !publicName input
  let bounds? : Thunk (Option (Nat × Nat)) := g.fixed.map fun env => do
    if loop.rows.isEmpty && (literal?.isSome || namedList && rows?.isSome &&
        loop.argument?.isNone && !publicName input) then return (0,0)
    let c := (span?.bind fun t => listArgument path t.name).getD c
    let s := Frame.FamilyDirective.selector #[] env c.tokens c.pos
    let range := Frame.Family.rangeOr (some (.inRows {} s.env)) arity (fun lo hi => some (lo,hi)) (pure none)
    let (bounds,_) ← (Pass.finish (range <* expect "<eof>") {c with tokens := s.tokens}).toOption
    bounds
  -- A fixed singleton interval supplies one row to the same guard
  -- and column projections as a literal list.
  let single? := if loop.rows.isEmpty && (span?.isSome || loop.argument?.isNone && Vive.Text.hasPair input '.') then
      bounds?.get.filter (fun (lo,hi) => hi == lo + 1) else none
  let literalList := literalList || single?.isSome
  let loop := single?.elim loop fun (lo,_) => {loop with argument? := none,rows := (b.family #[#[toString lo]]).rows}
  let fixed := g.fixed.map fun env => Id.run do
    let cleared := loop.names.foldl (fun acc key => acc.erase key) env
    if !alternatives.isEmpty then return cleared
    if loop.argument?.isSome then
      -- A forwarded list can choose the second cell without changing
      -- a literal first cell. Consult the written operand, never the
      -- replaceable sample selected by a default.
      let some r := issue? | return cleared
      let (text,supplied) := r.field none input
      unless supplied && text.front == '[' do return cleared
      let some cells := (listArgument path text).bind (literalRows arity) | return cleared
      let written := b.family cells
      let some row := written.rows[0]? | return cleared
      let mut known := cleared
      for key in written.names, cell in row, j in [:row.size] do
        if !(r.field (some input) cell).2 && written.rows.all (·[j]! == cell) then
          known := known.insert key cell
      return known
    if loop.rows.size == 1 then
      -- The caller can supply a hole beside a bare local column.
      -- An exact local binding still selects its own value.
      let cells := loop.rows[0]!.map fun value =>
        if g.body?.isSome && Frame.Family.inBraces value && !env.contains value &&
            openNames.get.contains value then value
        else Frame.Substitution.text value env
      return Frame.Substitution.addColumns cleared loop.names cells
    if loop.rows.isEmpty then
      if let some (lo,hi) := bounds?.get then
        if hi == lo + 1 then
          return Frame.Substitution.addColumns cleared loop.names (b.family #[#[toString lo]]).rows[0]!
    return cleared
  let range := g.body?.isSome && literal?.isNone && tokens.any fun t => t.text == ".." || t.text == "..="
  let scalar? := scalar?.bind fun binder => do
    let list ← if namedList then target?.bind fun a => listArgument path a.name else some c
    let cells ← literalRows 1 list <|> loop.argument?.map fun _ => #[]
    return {binder.family cells with argument? := loop.argument?, sites := .common site? b.index?}
  let issue? := issue?.filter fun r => !r.tupleOnly || tupleKey?.isSome
  let (loop,resolve?,inherited?,aliases?) := issue?.elim (loop,none,none,none) (·.issue g tupleKey? b.index? loop)
  let selected? := if let some outer := g.selected? then some fun names exact =>
    resolve?.elim #[] (· names exact) ++ (outer names exact).filter fun (name,_) =>
      -- A protected column supplies the plain form only if no earlier
      -- declaration claimed it.
      !loop.names.contains name || !name.contains '`' &&
        loop.names.contains (marker ("`" ++ Frame.Family.roleKey name ++ "`"))
    else resolve?
  let scalarRows := scalar?.elim g.scalarRows fun row => (g.loops.length,row) :: g.scalarRows
  let inherited? := if let some outer := g.inherited? then some fun names =>
    let near := inherited?.elim #[] (· names)
    near ++ (outer names).filter fun (key,_) => !near.any (·.1 == key)
    else inherited?
  return ({g with selector,bindings,fixed,bounds?,alternatives,selected?,inherited?,aliases?,scalarRows,loops := loop :: g.loops,dependency := input,literalList,reviewHeader?,rows?,collections},range)

/-- A splice with an interpolated member or field remains a pattern
    until its declaration or fragment is instantiated. -/
def spliceTerm? (word : String) : Option (String × Option String × String) := do
  guard (word.contains '.' && !Core.ByteLiterals.quoted word)
  if word.startsWith ".." then
    let (book,field) ← Identifier.qualified (word.drop 2)
    return (book,none,field)
  let (book,tail) ← Source.memberParts? word
  let (member,field) ← Identifier.qualified tail
  guard (field != "mask")
  return (book,some member,field)

def projectedDirective (row : Substring) :=
  Frame.FamilyDirective.control row || Frame.FamilyDirective.starts row "expand" ||
    (row.front == 'o' && Source.lineTokens row == ["order","by","name"])

inductive FragmentContent where
  | statements | members | delegation
  deriving BEq

private def memberWord (word : String) :=
  let value := fun (w : String) =>
    let bare := if w.back == ':' then w.dropRight 1 else w
    Identifier.valid bare || Core.ByteLiterals.quoted w || Core.ByteLiterals.packed w ||
      (Frame.CodeLabel.joined? w).isSome ||
      (Frame.integerConstant? w).isSome || (Frame.CodeColumns.floatingBits? .binary64 w).isSome
  ["(",")",".."].contains word || (spliceTerm? word).isSome || (Frame.CodeColumns.splitCell word).all value ||
    match word.splitOn "=" with
    | [name,n] => Identifier.valid name && value n
    | _ => false

/-- A caller can expand a syntax fragment in a catalog. Even `return 3`
    can supply a member named `return`. The column schema comes from
    the caller. Only statement bindings require a procedure scope. -/
def fragmentContent (f : Frame.DeclarationFamily) : FragmentContent := Id.run do
  unless f.statements && !f.assembly &&
    f.parameters.all (fun p => p.input matches .text | .capture .constant) do return .statements
  let declared := Thunk.mk fun _ => Frame.FragmentLocals.declared f.parameters #[]
  let keys := (placeholders f).map fun names => names.insertMany
    (f.locals.keys.map fun n => (n,Frame.Family.unbraced n))
  let mut stop := 0
  let mut seen : Std.HashSet String := {}
  let mut cells : Std.HashSet String := {}
  let mut found := false
  let mut previous? : Option Nat := none
  for i in [:f.body.size] do
    if i < stop || !Frame.FamilyBody.content f.body[i]! then continue
    let margin := Frame.FamilyBody.padding f.body[i]!
    if previous?.any (· < margin) then return .statements
    if (Frame.FamilyDirective.keyword? f.body[i]!.toSubstring.trimLeft matches some "for" | some "expand") then
      stop := (controlHeader f i keys.get.contains).1
      previous? := none
      continue
    let (last,text) := Frame.FamilyBody.group f.body i
    stop := last
    let row := text.toSubstring.trimLeft
    if projectedDirective row || row.toString.trimRight == "..body" then
      previous? := none
      continue
    if !f.locals.keys.isEmpty then
      if let .ok ts := lex f.file text (i+1) then
        if (Frame.FragmentLocals.targets declared.get ts).any f.locals.keys.contains then return .statements
    previous? := some margin
    let text := if text.contains '{' then Frame.Substitution.text text keys.get else text
    let line := Source.Headers.memberRow ⟨i+1,Source.tokens text,none,1⟩
    for entry in Frame.CodeColumns.groupedRow line do
      let key :: words := entry.words | return .statements
      let name := key.takeWhile (· != '=')
      unless Identifier.valid name do return .statements
      for w in words do
        if cells.contains w then continue
        unless memberWord w do return .statements
        cells := cells.insert w
      if margin == f.indent then
        if seen.contains name then return .statements
        seen := seen.insert name
      found := true
  return if found then .members else .delegation

def headingName (name : String) := Frame.Family.namedSource name || name.contains '{'

private def columnName (w : String) := headingName (w.takeWhile fun c => c != ':' && c != '=')

/-- A caller can supply both option names and column labels.
    Each possible schema gives positional cells their own roles. -/
def selectedColumns (words : List String) (bound : String → Bool) : List (List String) :=
  let can := fun (i : Nat) key => words[i]?.any fun w => w == key || suppliedWord bound key w
  let symbol := fun (w : String) => w.startsWith "VIVE_CODES_" || bound w || w.contains '{'
  let starts := if !can 2 "c" then [2] else if words[3]?.any symbol then [4,3,2] else [3,2]
  let markers := starts.flatMap fun i =>
    if !can i "lookup" then [i] else if can (i+2) "by" then [i+4,i+2,i] else [i+2,i]
  markers.eraseDups.filterMap fun i => do
    guard (can i "columns" && words[i+1]?.any columnName)
    (Source.catalog (words.take 2 ++ "columns" :: words.drop (i+1))).schema?

def productAccess := ["opaque","sealed","private"]

/-- With only a name, opaque declares a host type. -/
def opaqueName (kind : String) (next : Substring) :=
  kind == "opaque" && (next.dropWhile (!·.isWhitespace)).trimLeft.isEmpty

private structure OpenHead where
  staged : Bool
  allows : String → Bool
  row : Substring
  rest : Substring

/-- Walk [pub] [private] [mobile] kind or [pub] static kind.
    A supplied word can have several roles at one position. -/
private def suppliedHeads (row : Substring) (bound : String → Bool) : List OpenHead := Id.run do
  let mut s := row
  let mut bare := true
  let mut access := false
  let mut mobile := false
  let mut staged := false
  let mut out := []
  for i in [:4] do
    unless bare || access || mobile || staged do break
    let word := s.takeWhile (!·.isWhitespace)
    let op := word.toString
    let rest := {s with startPos := word.stopPos}
    let free := bound op
    let can := fun (k : String) => free || op == k ||
      ((op.front == '{' || op.front == k.front) && composedWord op k)
    if bare || access || mobile then
      if free || op.contains '{' || ["codes","type","resource","record","variant"].contains op then
        out := (⟨false,can,s,rest⟩ : OpenHead) :: out
    if staged && (can "codes" || can "table") then
      out := ⟨true,can,s,rest⟩ :: out
    mobile := (bare || access) && can "mobile"
    access := bare && productAccess.any can
    staged := bare && can "static"
    bare := i == 0 && can "pub"
    s := rest.trimLeft
  return out

private def columnBlock (s : Substring) := s.front == 'c' && Source.lineTokens s == ["columns"]

private def deferredFields? (fields : List String) (dynamic : Bool) (body : Thunk (List String))
    (keys : Frame.Substitution.Bindings) (resolve : String → Option String) : Option (List String) := do
  let mut deferred := dynamic
  if !deferred && fields.any (·.contains '=') && fields.any (·.contains '<') then
    deferred := fields.any (·.contains '{') || body.get.any (fun row => row.contains '{' && row.contains ':')
  let mut result := #["columns"]
  for (key,value?) in Frame.CodeColumns.constants fields do
    let mut field := Frame.Substitution.text key keys
    let ty := (field.dropWhile (· != ':')).drop 1
    let width := ty.takeWhile (· != '<')
    if keys.contains width then
      deferred := true
      let storage := ((resolve width).filter (· != width)).getD "word"
      field := field.dropRight ty.length ++ storage ++ ty.drop width.length
    if key.contains '{' || key.contains '`' then
      -- Named overrides use the same authored label as the schema.
      field := key.takeWhile (· != ':') ++ field.dropWhile (· != ':')
      let role := key.dropWhile (· != '<')
      let name := (Frame.CodeColumns.familyRole ((role.drop 1).dropRight 1)).1
      if name.contains '`' || (name.contains '{' && (keys.contains name || !Identifier.valid (Frame.Family.unbraced name))) then
        deferred := true
        field := field.takeWhile (· != '<') ++ role
    let raw := value?.elim field fun v => field ++ "=" ++ if keys.contains v then "{" ++ v ++ "}" else v
    result := result.push raw
  guard deferred
  return result.toList

private def codeRows (body : List String) :=
  let members := (body.filter Frame.FamilyBody.content).map fun s => Frame.ExpandedRow.mk s {number := 0}
  Frame.CodeProjection.collectColumns members

private def codeSchema (header : List String) (body : Thunk (List String)) :=
  ((Source.catalog header).schema?).getD (((codeRows body.get).head?.map (Source.tokens ·.text)).getD [])

private def codeLabels (rows : List String) (spell : String → String) : Option (Array String) :=
  let labels := (codeRows rows).map Frame.CodeProjection.label
  let labels := if labels.head? == some "columns" then labels.tail else labels
  if labels.isEmpty then none else some (labels.map spell).toArray

/-- Literal projected rows have the same heading as an ordinary
    catalog. Keep directives and caller-dependent storage symbolic. -/
private def projectedFields? (source : Array String) (site : Nat) (s : Substring) (heads : List OpenHead)
    (keys : Frame.Substitution.Bindings) (resolve : String → Option String) : Option (List (List String)) := do
  let projected := Source.projectedCollection s
  let literal := projected || Source.codesHead s
  let opened? := if literal then none else heads.findSome? fun h =>
    if h.staged && h.allows "codes" then some h.row else none
  guard (literal || opened?.isSome)
  let raw := Source.catalogWords (opened?.getD s)
  let header := if projected then raw.tail else raw
  let projected := projected || opened?.isSome
  if header.head? == some "table" then return []
  let body := Thunk.mk fun _ => (declarationRows source site true).toList.drop 1
  let dynamic := fun row : String =>
    let bare := row.toSubstring.trimLeft
    projectedDirective bare || columnBlock bare
  let mut deferred := projected && body.get.any dynamic
  if projected && !deferred && body.get.any (·.contains '(') then
    deferred := body.get.any fun row => (Source.tokens row).any fun w =>
      let key := if keys.contains w then w else Frame.Family.unbraced w
      (spliceTerm? w).isSome || (keys.contains key && (resolve key).any fun t => (spliceTerm? t).isSome)
  let choices := if deferred then selectedColumns header keys.contains else []
  unless choices.isEmpty do
    return choices.filterMap (fun schema => deferredFields? schema.tail true body keys resolve)
  let schema := codeSchema header body
  let supplied := suppliedWord keys.contains "columns"
  unless schema.head?.any (fun w => w == "columns" || deferred && supplied w) do
    if deferred && opened?.isNone then return [] else none
  return [← deferredFields? schema.tail deferred body keys resolve]

def Scopes.columns? (s : Scopes) (site : Nat) := (s.at? site).bind (·.fields?)

private def literalHeader (text : String) :=
  let row := text.toSubstring
  if !Source.RowHead.begins (Source.RowHead.bare row) ["static","codes"] then text
  else
    let words := (Source.catalogWords row).tail
    " ".intercalate (if Source.RowHead.begins row ["pub"] then "pub" :: words else words)

/-- An input named after a keyword can still replace it.
    Only a fixed declaration kind can hide a lexical name. -/
def literalKind (row : Substring) (bound : String → Bool) :=
  let bare := Source.RowHead.bare row
  let fixed := fun (key : String) => !key.contains '{' && !bound key
  let key := kindWord bare
  (row.startPos == bare.startPos || !bound "pub") && fixed key &&
    if productAccess.contains key then
      (Source.RowHead.after? bare key).all fun next =>
        opaqueName key next || fixed (kindWord next) && (Source.RowHead.after? next "mobile").all (fixed ∘ kindWord)
    else if ["static","policy","asm","mobile"].contains key then
      (Source.RowHead.after? bare key).all (fixed ∘ kindWord)
    else true

private def siblingScope (q : Option Frame.CodeProjection.Prefix) (repeated := false) : Frame.Family.Scope :=
  q.elim {} fun book => {codes := book.codes repeated,bindings? := some {}}

private def substitutes (env : Frame.Substitution.Bindings) (text : String) :=
  !(Frame.Substitution.scan text env 0 0 ⟨"",{number := 0}⟩).origin.changes.isEmpty

private def Scope.spelling (g : Scope) (key : String) :=
  if key.contains '{' then Frame.Substitution.text key g.bindings else key

/-- A preceding declaration shadows the file catalog. If its rows
    still require caller syntax, leave the selector symbolic. -/
private def readSibling (f : Frame.DeclarationFamily) (g : Scope) (parent : Nat)
    (defs : Thunk Frame.TemplateScope) (i : Nat) (head : Substring) (deferred : Bool)
    (prior : Siblings) (repeated : Bool) : Option (String × Sibling × Siblings) := do
  let text := head.toString
  let header : Source.Rows.HeaderRow := ⟨(Source.Rows.Cursor.mk 0 i).row text,Nat.zero_le _,rfl⟩
  let names := Source.LocalNames.Inventory.add {} header
  let catalog := !names.codes.isEmpty
  let (key,_,_) ← names.codes[0]? <|> names.tables[0]? <|> names.nominal[0]?
  let last := Frame.FamilyBody.nextStart f.body
    (fun s => Frame.FamilyBody.padding s < g.indent || Source.Rows.topLevel (s.toSubstring.drop g.indent)) (i+1)
  let read : Thunk Frame.CodeProjection.Prefix → Option Frame.CodeProjection.Prefix := fun before => Id.run do
    let lines := (f.body.extract i last).mapIdx fun j row => if j == 0 then text else row.drop g.indent
    -- A variable name can still supply fixed members or fields.
    let lines := if !key.contains '{' then lines else
      let ws := Source.catalogWords lines[0]!.toSubstring
      let k := if ws.head? == some "static" then 2 else
        ws.length - (Source.recordModifiers (Source.nominalHeader ws).2).2.2.length + 1
      lines.set! 0 (" ".intercalate (ws.set k (ws[k]!.replace key (g.spelling key))))
    let projected? : Option (Array Frame.ExpandedRow) ← if deferred then do
      if !Source.projectedCollection lines[0]!.toSubstring then return none
      for j in [:lines.size] do
        let text := if j == 0 then " ".intercalate ((Source.catalogWords lines[0]!.toSubstring).drop 3) else lines[j]!
        if substitutes g.bindings text then return none
      let scope := {before.get with
        stop := 0, products := prior.book.map (·.products.get), layouts := prior.book.map (·.layouts.get)}
      let .ok result := Frame.CodeProjection.expand f.file lines 0 #[] scope defs.get | return none
      pure (some result.rows)
    else pure none
    if !names.tables.isEmpty then
      let lines := projected?.elim lines fun items => items.map (·.text)
      let readRow := fun path text line => do
        let tokens := Frame.rowTemplate (← lex path text line)
        return (← Pass.finish (Frame.Family.tableLine cell <* expect "<eof>") {path,tokens}).1
      let .ok d := Frame.LiteralTable.readLines (some f.file) lines (i+1) 0 id readRow | return none
      let p := before.get
      -- An issued table shadows the provider even if the relative row
      -- number happens to match the provider's source location.
      let name := d.header.words[2]!
      let value := Thunk.pure (p.groups.group? name,some (Frame.NamedRows.ofDeclaration d))
      return some {p with groups := {p.groups with rendered := p.groups.rendered.insert name value}}
    let rows := projected?.getD (lines.mapIdx fun j s =>
      (⟨if j == 0 then literalHeader s else s,{number := i+j+1}⟩ : Frame.ExpandedRow))
    let mut p := before.get
    if let some (label,_,_) := names.nominal[0]? then
      let name := g.spelling label
      -- A variant with unresolved cases cannot use the namesake provider.
      if catalog then
        let items := Thunk.pure (none,p.groups.namedRows? name)
        p := {p with groups := {p.groups with rendered := p.groups.rendered.insert name items}}
      -- The provider's earlier aliases still refer to its own nominal.
      -- Reserve a separate identity for a sibling that shadows it.
      if (p.products.get.types.lookup? name).isSome then
        let key := "#`sibling_" ++ name
        let products := p.products.map fun old => {old with types := old.types.insert name key}
        let source := p.groups.products.map fun source =>
          {source with name? := fun n => if n == name then some key else source.name? n}
        p := {p with products,groups := {p.groups with products := source}}
    return (Frame.CodeProjection.Prefix.advance {p with stop := 0} f.file rows i).toOption
  let pending := Thunk.mk fun _ => read prior.book
  -- Catalogs and ordinary layouts don't require earlier products.
  -- An alias can depend on a sibling through a type argument.
  let bare := Source.RowHead.bare header.slice
  let inputs := if !Source.RowHead.begins bare ["type"] then [] else
    (Frame.CodeProjection.aliasInputs? (Frame.TypeNames.dataNotation (Source.lineTokens bare))).getD []
  let selected := if inputs.any (fun key => prior.definite.contains (key,true)) then pending else
    Thunk.mk fun _ => read prior.catalog
  let body := Thunk.mk fun _ => (declarationRows f.body i true).toList.drop 1
  let spelling := fun word => if g.bindings.contains word then marker word else Source.labelName word
  let columns := Thunk.mk fun _ =>
    let words := Source.catalogWords (literalHeader text).toSubstring
    let layout := (Source.codeParts words).2
    let schemas := if layout.head? == some "columns" then [layout] else
      let offered := selectedColumns words g.bindings.contains
      if offered.isEmpty then [codeSchema words body] else offered
    let fields := schemas.flatMap fun schema =>
      if schema.head? == some "columns" then Frame.CodeColumns.constants schema.tail else []
    fields.map fun (field,_) => spelling (field.takeWhile (· != ':'))
  let labels? := if !Source.codesHead text.toSubstring then .pure none else
    body.map fun rows => codeLabels rows spelling
  let declaration : Sibling :=
    ⟨last,catalog,deferred || !names.tables.isEmpty,selected.map (siblingScope · repeated),columns,labels?,inputs,parent,read⟩
  let complete := {prior with
    book := pending.map (fun q => q.getD prior.book.get)
    catalog := if declaration.product then prior.catalog else selected.map (fun q => q.getD prior.catalog.get)}
  return (key,declaration,complete)

/-- A supplied keyword can produce several declarations. Register the
    selector once and read its possible layouts only when selected. -/
private def sibling (f : Frame.DeclarationFamily) (g : Scope) (parent : Nat)
    (defs : Thunk Frame.TemplateScope) (i : Nat) (row : Substring)
    (declared deferred : Bool) (heads? : Option (List OpenHead)) (prior : Siblings) : Siblings := Id.run do
  let read := readSibling f g parent defs i
  let pattern := fun key => if g.bindings.contains key then "{" ++ Frame.Family.unbraced key ++ "}" else key
  let mut out := prior
  if declared then
    if let some (key,d,m) := read row deferred prior false then
      let pat := pattern key
      if parent == 0 && heads?.isNone && !pat.contains '{' then
        return {m with definite := m.definite.insert (key,d.product) d}
      out := {out with possible := (pat,g.spelling key,d.product,.pure [d]) :: out.possible}
  let some heads := heads? | return out
  let changes := substitutes g.bindings
  let dynamic := Thunk.mk fun _ => (declarationRows f.body i true).any changes 1
  for ⟨staged,allows,_,rest⟩ in heads do
    let name := (rest.trimLeft.takeWhile (!·.isWhitespace)).toString
    let key := Source.memberName (Source.Targets.name name)
    unless headingName key do continue
    let label := g.spelling key
    let varies := Thunk.mk fun _ => (Source.lineTokens rest).tail.any changes || dynamic.get
    for product in if staged then [false] else [false,true] do
      let forms := if staged then ["table","codes"] else
        if product then ["resource","record","type"] else ["variant","codes"]
      let variants := Thunk.mk fun _ => forms.filterMap fun form => do
        guard (allows form)
        let text := (if staged then "static " else "") ++ form ++ rest.toString
        guard (text != row.toString)
        let (_,d,_) ← read text.toSubstring (Source.projectedCollection text.toSubstring) prior product
        let scope := d.scope.get
        let selected := if product then !d.inputs.isEmpty || (scope.fields? label).isSome else
          (scope.codes.group? label).isSome != (scope.codes.namedRows? label).isSome
        guard (selected || varies.get)
        return d
      out := {out with possible := (pattern key,label,product,variants) :: out.possible}
  return out

private def Siblings.matching (m : Siblings) (i : Nat) (fields : Bool) (k : String) :=
  m.possible.flatMap fun (pat,label,field,ds) =>
    if field != fields || !(pat == k || composedWord pat k) then [] else
    ds.get.filterMap fun d => if d.after ≤ i then some (pat,label,d) else none

/-- A conditional alias can name a product or project one of its arguments.
    Follow those operands in the scope at the selector. Visit each name once,
    even if several aliases take the same argument. -/
private def Siblings.candidates (m : Siblings) (i : Nat) (name : String) (product : Bool) : List Collection :=
  if m.possible.isEmpty then [] else
  let (key,fields) := Frame.Family.rowSource name product
  let select := fun scope (k : String) =>
    (⟨scope,if fields && !product then k ++ "(..)" else k,false⟩ : Collection)
  let matching := fun k => (m.matching i fields k).map Prod.snd
  let direct := matching key
  let choices := direct.map fun (k,d) => select d.scope.get k
  if !fields then choices else Id.run do
    let find := fun k =>
      (k,m.definite[(k,true)]?,if k == key then direct else matching k)
    let .ok read := Analysis.Reachable.foldFromRoots [key] find
      (fun (_,d,vs) => .ok (d.elim [] (·.inputs) ++ vs.flatMap (·.2.inputs)))
      (fun acc item => item :: acc) [] | return []
    let items := read.value
    let varying := items.filter fun item => !item.2.2.isEmpty
    if varying.isEmpty then return []
    -- With one varying name, project each actual type application.
    -- Arguments that the alias discards contribute no field names.
    if let [(k,_,variants)] := varying then
      if k == key && !items.any (·.2.1.isSome) then return choices
      if k == key || variants.all (·.1 == k) then
        return variants.map fun (label,d) => select (siblingScope (d.read m.book)) (if k == key then label else key)
    -- An alternative inside one block emits its declarations together.
    let peers := varying.filterMap fun (k,_,vs) => match vs with
      | [(n,d)] => if k == n then some d else none
      | _ => none
    if let d :: _ := peers then
      if d.group != 0 && peers.length == varying.length && peers.all (·.group == d.group) then
        let ordered := peers.mergeSort (·.after ≤ ·.after)
        let book := ordered.foldlM (fun b d => d.read (.pure b)) m.book.get
        if book.isSome then return [select (siblingScope book) key]
    let catalog : Frame.Family.Scope := {codes := m.catalog.get.codes, bindings? := some {}}
    return choices ++ items.flatMap fun (k,d,variants) =>
      if k == key then [] else
      let shapes := (k,d.elim catalog (·.scope.get)) :: variants.map fun (n,d) => (n,d.scope.get)
      shapes.filterMap fun (n,scope) => (scope.fields? n).map fun _ => select scope n

/-- A generated code member can index a column of a file table. -/
structure IssuedField where
  catalog : String
  column : String
  rows? : Option (Array String)

def Scopes.issuedFields (g : Scopes) (i : Nat) (active : Nat → Bool) (name member field : String) :
    List IssuedField :=
  let candidates := (g.earlier? i name).elim (g.issued.get.matching i false name) fun d => [(name,name,d)]
  candidates.flatMap fun (pattern,label,d) =>
    if !d.catalog || !active d.group then [] else
    let group? := d.scope.get.codes.group? label
    let read (group : Frame.CodeGroup) : List String :=
      if !member.contains '{' && !group.byName.contains member then [] else
      if d.columns.get.any (·.contains '{') then d.columns.get else
      if !field.contains '{' then (group.column? field).toList.map (·.field) else
      (group.columns.get.val.toOption.getD #[]).toList.map (·.field)
    let fields := group?.elim d.columns.get read
    let cells : Frame.Substitution.Bindings := g.groups[d.group]?.elim {} fun scope =>
      scope.fixed.get.map fun _ cell => if scope.bindings.contains cell then marker cell else cell
    let render := fun text => Frame.Substitution.text text cells
    let rows? : Option (Array String) := match group? with
      | some group => if member.contains '{' then some (group.members.map Prod.fst) else none
      | none => d.labels?.get.map (·.map render)
    fields.map fun field => {catalog := render pattern,column := render field,rows?}

def Scopes.targets (s : Scopes) : Array (Array (Option ExpansionTarget)) :=
  s.groups.filterMap fun g =>
    if g.visible && !g.expansions.isEmpty then some (g.expansions.map (·.callee?)) else none

/-- Coalesce equal requirements with the same selected helpers in this scope.
    Two suppliers can quote the same price and change independently. -/
private def distinct (uses : Array StepUse) (project : StepUse → Json → α) : Array α := Id.run do
  let emit := fun (u : StepUse) (steps : List Nat) =>
    project u (if steps.isEmpty then u.row else u.row.setObjVal! "steps" (toJson steps.reverse))
  if uses.size < 2 then return uses.map fun u => emit u u.step?.toList
  let mut printed : Std.HashMap (Option ExpansionTarget × Json × Bool) Nat := {}
  let mut output : Array (StepUse × List Nat) := #[]
  for u in uses do
    let (earlier,next) := printed.getThenInsertIfNew? (u.callee?,u.row,u.step?.isSome) output.size
    printed := next
    if let some i := earlier then
      if let some step := u.step? then
        output := output.modify i fun (fact,seen) =>
          (fact,if seen.head? == u.step? then seen else step :: seen)
    else output := output.push (u,u.step?.toList)
  return output.map fun (u,steps) => emit u steps

private def sameUses (left right : Array StepUse) :=
  let boundRow := fun (u : StepUse) (row : Json) => (u.callee?,row)
  distinct left boundRow == distinct right boundRow

def addExpansions (row : Json) (uses : Array StepUse) : Json :=
  if uses.isEmpty then row else row.setObjVal! "expansions" (.arr (distinct uses fun _ row => row))

private def Scope.addUses (scope : Scope) (row : Json) :=
  let row := addExpansions row scope.expansions
  if scope.exits.isEmpty then row else row.setObjVal! "exits" (.arr (distinct scope.exits fun _ row => row))

abbrev exitForms := Frame.Logical.Layout.Line.transfers

private def exitHeads := Std.HashMap.ofList (("..body" :: "if" :: "else" :: "on" :: exitForms).map
  fun name => (name.front,name))

/-- A syntax input or a selected column can supply a command anywhere
    in the row, including after a call. Closed rows use the literal filter. -/
@[noinline] def transferRows (f : Frame.DeclarationFamily) : Thunk (Substring → Bool) :=
  let selected := f.locals.selected?.isSome ||
    !f.locals.keys.isEmpty && f.body.any (fun s => Frame.FamilyDirective.starts s.toSubstring.trimLeft "static")
  if selected then .pure fun _ => true else
  let inputs := f.parameters.filterMap fun p => if p.input matches .text then some p.key.front else none
  let direct := fun (s : Substring) => Id.run do
    let word := s.trimLeft
    if word.front == '{' && word.contains ':' then return true
    if let some head := exitHeads[word.front]? then
      if (Source.RowHead.dropPrefix? word head).isSome then
        if !(head matches "if" | "else" | "on") || !inputs.isEmpty ||
            word.any (fun c => c matches 'r' | 'l' | 'c' | 'g' | '(') then return true
    if !inputs.isEmpty then
      if inputs.contains word.front || word.contains '{' then return true
      -- A syntax input can separate a match key or call from a
      -- literal transfer, or supply the transfer through another input.
      let mut supplied := false
      for initial in inputs do
        if word.contains initial then
          if supplied then return true
          supplied := true
      if supplied && word.any (exitForms.map String.front).contains then return true
    return word.contains 'o' && (word.splitOn "or").tail.any fun tail =>
      Frame.Logical.Layout.Line.exitWord (kindWord tail.trimLeft)
  .pure fun s => direct s || s.contains '>' &&
    (Source.RowHead.dropPrefix? (s.trimLeft.dropWhile Frame.Template.nameChar).trimLeft ":=").isNone &&
    (s.splitOn "=>").tail.any direct

/-- Walk the clauses backwards so each guard reads the binding at its
    own site. An earlier input can be shadowed by a loop or a local word.
    A call in an else arm also depends on the corresponding test. -/
def Scopes.guarded (all : Scopes) (calls : List GuardCall) (rootCalls := false)
    (plan? : Option ControlPlan := none) : Scopes := Id.run do
  let ordered := plan?.isSome
  if all.clauses.isEmpty then return all
  if calls.isEmpty && all.active && !all.groups[0]!.assembly then return {}
  let read := fun (g : Scope) (used : Std.HashSet String) (text : String) =>
    let keys := if !text.contains '`' then g.bindings else if !all.words.isEmpty then staticKeys g.bindings else Id.run do
      -- A code in one column does not make another column a word.
      let mut keys := g.bindings
      for loop in g.loops do
        for name in loop.names, i in [:loop.names.size] do
          if Identifier.valid name && loop.rows.any (fun r => Vive.Text.hasPair r[i]! ':') then
            keys := keys.insertIfNew ("`" ++ name ++ "`") name
      return keys
    mentions keys used text
  let mut out := all.groups
  let mut paired : Std.HashSet Nat := {}
  let mut rebound : Std.HashSet String := {}
  let mut needed : Array (Option (Std.HashSet String)) := Array.replicate out.size none
  let uses := calls.map fun q => (q.site,Clause.call q)
  for (_,clause) in uses.merge all.clauses (fun a b => a.1 ≥ b.1) do
    match clause with
    | .call use =>
      let i := all.sites[use.site]!
      let used := use.inputs.foldl (read out[i]!) (needed[i]!.getD {})
      needed := needed.set! i (some used)
      if let some row := use.row? then
        out := out.modify i fun g => {g with expansions := g.expansions.push (stepUse plan? use.site row use.callee?)}
      if let some row := use.exit? then
        -- A supplied heading can also introduce a static iteration.
        -- Its worker exit belongs to the heading's enclosing scope.
        let target := if use.workerSite? == some out[i]!.site then out[i]!.parent else i
        out := out.modify target fun g => {g with exits := g.exits.push (stepUse plan? use.site row)}
    | .bind i key input =>
      let name := Frame.Family.unbraced key
      let some active := needed[i]! | continue
      unless active.contains name do continue
      let g := out[i]!
      rebound := rebound.insert name
      out := out.set! i {g with definitions := g.definitions.push (key,input)}
      needed := needed.set! i (some (read g (active.erase name) input))
    | .enter i op range =>
      let g := out[i]!
      let test := op == "if" || op == "else"
      -- Even when no operand uses the index, a counted loop can be empty.
      let required := if g.assembly then test || range else test && paired.contains g.parent
      if !required && needed[i]!.isNone then
        out := out.set! i {g with visible := false}
        continue
      if test && !g.assembly then
        paired := if op == "else" then paired.insert g.parent else paired.erase g.parent
        -- Two plain arms can impose the same input requirements in
        -- the same order. A root with other calls keeps its source order.
        if op == "if" && (g.parent != 0 || !rootCalls) && (!g.expansions.isEmpty || !g.exits.isEmpty) && g.definitions.isEmpty then
          if let some right := out[i+1]? then
            if right.parent == g.parent && right.selector == "static else" && right.definitions.isEmpty &&
                !(out[i+2]?.any (·.parent == i+1)) && sameUses g.expansions.reverse right.expansions &&
                sameUses g.exits.reverse right.exits then
              out := (out.set! i {g with visible := false}).set! (i+1) {right with visible := false}
              out := out.modify g.parent fun p => {p with expansions := p.expansions ++ g.expansions,exits := p.exits ++ g.exits}
              continue
      let mut active := needed[i]!.getD {}
      let names := if op != "for" then #[] else g.loops.head?.elim #[] (·.names)
      let loop := ordered && op == "for" || names.any fun key => active.contains (Frame.Family.unbraced key)
      let dependency := if test then g.selector else if loop || range then g.dependency else ""
      if loop then
        for key in names do active := active.erase (Frame.Family.unbraced key)
      unless dependency.isEmpty do active := read g active dependency
      let pending := (needed[g.parent]!).elim active (·.insertMany active.toList)
      needed := needed.set! g.parent (some pending)
      let shown := {g with dependency,definitions := g.definitions.reverse,expansions := g.expansions.reverse,exits := g.exits.reverse}
      let mask := fun (rows : Array (Array String)) => rows.map fun row =>
        row.mapIdx fun j cell => if names[names.size-row.size+j]? == some "_" then "_" else cell
      let shown := if !loop then {shown with rows? := none,collections := []}
        else if ordered && names.contains "_" then
          {shown with rows? := shown.rows?.map mask,collections := shown.collections.map (fun (n,rs) => (n,mask rs))}
        else shown
      out := out.set! i shown
  return {all with groups := out,sourceRows? := some all.groups,rebound,guards := needed[0]!.getD {},calls,clauses := []}

/-- A closed test reads each catalog in its supplying scope. Keep
    replaceable slots and columns open even beside a lexical namesake. -/
private def guardBooks (g : Scope) (earlier : Thunk Siblings)
    (catalog : String → Option Collection) (publicName : String → Bool)
    (test : String) : Frame.DeclarationFamily.BookSource :=
  -- A column can take the name of an otherwise literal catalog.
  if !g.loops.isEmpty || !(Vive.Text.hasPair test ':') then .pure (.ok {}) else
  let keys := g.bindings.map fun k _ => k
  let slots := (mentions keys {} test).toList
  if slots.isEmpty then earlier.map fun view => .ok view.catalog.get.codes else
  -- Code lookup decodes a whole quote. Its other role can name
  -- a different column, so let the issued row settle that test.
  if slots.any (fun k => publicName k || k.contains '`') then .pure (.ok {}) else
  earlier.map fun view =>
    let read := fun (word : String) => do
      if (mentions keys {} word).isEmpty then view.catalog.get.codes.group? word else
      let source ← catalog word
      guard (!source.argument)
      if !source.name.contains '{' then source.scope.codes.group? source.name else
      let mut names : Frame.Substitution.Bindings := {}
      for key in slots do
        let part ← catalog key
        guard (!part.argument)
        names := names.insert key part.name
      source.scope.codes.group? (Frame.Substitution.text source.name names)
    .ok {indirect := some read}

private def Scope.canSplice (g : Scope) (words : Thunk Frame.Substitution.Bindings)
    (tokens : Array Token) (start : Nat) :=
  tokens.any (fun t => t.text == "&&" || t.text == "||") start &&
    tokens.any (fun t => words.get.contains t.text && !g.loops.any (·.names.contains t.text)) start

/-- Earlier words retain a symbolic expression when a static input is
    still open. Read the same lexical operands across private copies. -/
private def Scope.predicate (g : Scope) (f : Frame.DeclarationFamily)
    (prior : List (Nat × String × String)) (tokens : Array Token) (start : Nat)
    (openColumns := false) : Option Expr := do
  -- A later static word in this scope may shadow the ordinal.
  let ordinal? : Option String := do
    guard (prior.isEmpty && !g.dependency.isEmpty && tokens.any fun t => t.text matches "<" | "<=" | ">" | ">=")
    let loop ← g.loops.head?
    let .common _ (some key) := loop.sites | none
    guard (!f.parameters.any fun p => Frame.Family.roleKey p.key == key)
    return key
  guard (ordinal?.isSome || !prior.isEmpty || tokens.any fun t => t.text matches "&&" | "||" | "==" | "!=")
  let private_ := fun slot =>
    let key := Frame.Family.roleKey slot
    !f.parameters.any (fun p => !(p.input matches .capture .constant) && Frame.Family.roleKey p.key == key) &&
      !g.overlapsColumn key
  -- An unrestricted syntax operand can splice operators. Its whole
  -- initializer is one private result, with no projected internal type.
  let supplied := f.parameters.foldl (init := ({} : Std.HashSet String)) fun s p =>
    if p.input.captured then s else s.insert (Frame.Family.roleKey p.key)
  let supplied := g.loops.foldl (init := supplied) fun s l =>
    if l.argument?.isNone && !openColumns then s else l.names.foldl (fun s k => s.insert (Frame.Family.roleKey k)) s
  let read := fun (ts : Array Token) (pos : Nat) => do
    let args ← Frame.Logical.Static.opaqueGroups? (Frame.FamilyDirective.operands #[] {} ts pos)
      (fun t => ordinal? != some t.text && supplied.contains (Frame.Family.roleKey t.text))
    let args := args.map fun t =>
      if t.text.front == '{' || t.text.front == '`' && private_ t.text then
        {t with text := Frame.Family.unbraced t.text,role := .spelling t.text} else t
    ((Pass.finish (Vive.Surface.expression <* expect "<eof>")
      {path := f.file,tokens := args.push ts.back!}).toOption).map Prod.fst
  let term ← read tokens start
  let written := fun (t : Token) => if let .spelling name := t.role then name else t.text
  let reduce := fun (locals : Std.HashMap String Expr) term =>
    let lookup := fun (t : Token) =>
      let name := written t
      locals[name]? <|> if f.parameters.any (·.key == name) then none else if name.front == '{' then
          let word := Frame.Family.unbraced name
          locals[word]? <|> if f.parameters.any (·.key == word) then
            -- The formal's explicit hole can rebind a quoted static input.
            locals[marker (Frame.Family.roleKey word)]?
          else
            let quoted := "`" ++ word ++ "`"
            locals[marker quoted]? <|> locals[quoted]?
        else if name.front == '`' then locals[Frame.Family.roleKey name]? else none
    Frame.Logical.Static.reduceTest {} f.file lookup
      (fun x y => written x == written y && (!(written x).isEmpty || x.toSite == y.toSite)) term
  let mut locals : Std.HashMap String Expr := {}
  let mut last? : Option (String × Expr) := none
  -- A supplied binder can replace a name in an earlier expression.
  let prior := prior.takeWhile fun p => private_ p.2.1
  for (i,_,rhs) in prior.reverse do
    let previous? := last?
    last? := none
    let .ok raw := (f.selector i).2 | continue
    let ts := Frame.rowTemplate raw
    let .ok (binding,c) := Frame.StaticWord.binder f.file ts 0 | continue
    let value := if let some (_,saved) := previous?.filter (·.1 == rhs) then saved else
      (read ts c.pos).elim (.name {ts[1]! with text := binding}) (reduce locals)
    let bound := Frame.Family.roleKey binding
    last? := if ts.any (fun t => Frame.Family.roleKey t.text == bound) c.pos then none else some (rhs,value)
    locals := locals.insert binding value
  -- A list can change without making its index negative. An ordered
  -- comparison with a fixed integer has at most one transition.
  let bounded? : Option Bool := do
    let key ← ordinal?
    let .binary op x y := term | none
    guard (op.text matches "<" | "<=" | ">" | ">=")
    let index := fun (x y : Expr) =>
      if let .name t := x then written t == key && (Frame.integerAtom? y).isSome else false
    let left := index x y
    guard (left || index y x)
    let zero := Expr.literal (op.toSite.token "0") 0
    let test := if left then Expr.binary op zero y else Expr.binary op x zero
    let .boolean _ value := reduce {} test | none
    let increasing := if left then op.text.front == '>' else op.text.front == '<'
    guard (value == increasing)
    return value
  if let some value := bounded? then return .boolean term.site value
  return reduce locals term

private def truth? : Expr → Option Bool
  | .boolean _ result => some result
  | _ => none

private def Scope.aliasTruth? (g : Scope) (f : Frame.DeclarationFamily)
    (prior : List (Nat × String × String)) (tokens : Array Token) (start : Nat)
    (openColumns := false) : Option Bool :=
  (g.predicate f prior tokens start openColumns).bind truth?

/-- Two different headings can bind one spelling. Keep fixed operands
    intact when issuing the possible overlapping roles of these columns. -/
private def Scope.guardCalls (g : Scope) (f : Frame.DeclarationFamily)
    (issue? : Option ColumnResolver) (inputs : Frame.Substitution.Bindings) (words : List String := []) :
    Array (Thunk IssuedCall) := Id.run do
  let headers := g.loops.map fun l => l.names.toList.map Frame.Family.roleKey
  let headers := if words.isEmpty then headers else words :: headers
  let values := declarationCaptures f
  let entry := fun bindings => Core.deferredIndex fun _ =>
    ({use := representativeUse {name := "",family := f,bindings,values} bindings} : IssuedCall)
  let captured := f.parameters.any fun p => (p.input matches .capture .constant) && words.contains (Frame.Family.roleKey p.key)
  let mut calls := if captured then #[entry inputs] else #[]
  for p in f.parameters do
    if p.input.captured then continue
    let supplies := fun (names : List String) => names.contains (Frame.Family.roleKey p.key)
    let offered := headers.filter supplies
    if offered.isEmpty then continue
    let peers := if offered.tail.isEmpty then headers.filter (!supplies ·) else headers
    let exact? := (issue?.map fun resolver => resolver.field none p.key).filter (!·.2)
    for name in peers.flatten.eraseDups do
      for word in roleSpellings name do
        if exact?.any (fun actual => actual.1 != word) then continue
        let call := entry (inputs.insert p.key word)
        calls := calls.push call
        if word.front != '{' then
          calls := calls.push (call.map fun use =>
            {use with headers := #[ambientHeader f.firstLine [marker word] [marker name]],pad := "    "})
  return calls

/-- Recheck the written condition without default values. A supplied
    role may reopen a column while leaving the whole condition fixed. -/
def Scopes.invariant? (all : Scopes) (f : Frame.DeclarationFamily) (g : Scope)
    (openColumns := false) : Option Bool := do
  let raw ← (f.selector g.site).2.toOption
  let prior := (all.words.getD g.parent []).dropWhile (·.1 >= g.site)
  all.groups[g.parent]!.aliasTruth? f prior (Frame.rowTemplate raw) 2 openColumns

/-- Keep the test fixed only when the statement binder cannot open the
    other arm. The empty body identifies the arm without executing it. -/
private def Scopes.fixedArm (all : Scopes) (f : Frame.DeclarationFamily) (g : Scope)
    (calls : List Nat → Array (Thunk IssuedCall)) (test : Bool) : Option Bool := Id.run do
  if let some fixed := all.invariant? f g then return some fixed
  let some columns := Scopes.columnLines? (.pure all) g.site g.loops true | return some test
  let columns := all.inputColumns f g.site columns ++ [g.site]
  let calls := calls columns
  let width := Frame.FamilyBody.groupEnd f.body g.site 0 true - g.site
  for entry in calls do
    let call := entry.get
    let .ok headers := call.rows columns #[] | continue
    let indent := headers[headers.size - width]!.text.takeWhile (· == ' ')
    let arm : Frame.ExpandedRow := ⟨indent ++ "  ()",default⟩
    let rows := headers.push arm
    let rows := if test then (rows.push ⟨indent ++ "static else",default⟩).push arm else rows
    let .ok (_,ts,_,_) := issuedSpelling f.file rows headers.size true (offer := true) (openRows := false) | continue
    if ts.any (fun t => t.line == rows.size && t.text != "<eof>") then return none
  return some test

/-- Keep one symbolic copy of each declaration block. A named collection
    contributes the rows it binds without multiplying the emitted headings. -/
def scopes (f : Frame.DeclarationFamily) (identity : Thunk Frame.Substitution.Bindings)
    (catalog : String → Option Collection) (catalogs : (Bool → Array String) → Catalogs)
    (product : Scope → Substring → Option String) (defs : Thunk Frame.TemplateScope)
    (provider : Thunk Frame.CodeProjection.Prefix) (workerBodies := false)
    (issue? : Option ColumnResolver := none)
    (publicName : String → Bool := fun _ => false) : Scopes := Id.run do
  let expands := Thunk.mk fun _ => workerBodies || f.body.any fun s => Frame.FamilyDirective.invokes s.toSubstring
  let fragment := f.assembly || f.statements
  let openNames := Thunk.mk fun _ =>
    let inputs : Frame.Substitution.Bindings := f.parameters.foldl (init := {}) fun names p =>
      if p.input.captured || issue?.isSome && !publicName p.key then names else names.insert p.key p.key
    guardInputs {} inputs true
  let worker := fun s => Source.Bodies.functionHead s && expands.get
  if !fragment && !f.body.any (fun s =>
      let row := s.toSubstring.drop f.indent
      Frame.FamilyDirective.starts (Source.RowHead.bare row.trimLeft) "static" || columnBlock row.trimLeft ||
        Source.Bodies.isNamespace row || Source.codesHead row || Frame.variantHead row ||
        Source.RowHead.begins (Source.RowHead.bare row) ["asm","fn"] || worker row) then return {}
  let mut groups : Array Scope :=
    #[{indent := f.indent,bindings := identity.get,assembly := f.assembly,body? := if fragment then some 0 else none}]
  let mut words : Std.HashMap Nat (List (Nat × String × String)) := {}
  let mut clauses := if fragment then [(0,Clause.enter 0 "fragment" false)] else []
  let candidates : Std.HashSet Nat := f.locals.selected?.elim {} fun heads =>
    heads.rows.foldl (init := {}) fun found row =>
      (row.tokens?.bind (·[0]?)).elim found fun t => found.insert (t.line-1)
  let mut sites := Array.replicate f.body.size 0
  let mut earlier : Thunk Siblings := .pure {catalog := provider}
  let mut products? := none
  for i in [:f.body.size] do
    let parent := sites[i]!
    let g := groups[parent]!
    let mut s := f.body[i]!.toSubstring.drop g.indent
    let privateBody := g.body?.isSome
    let top := !privateBody && g.fields?.isNone && Source.Rows.topLevel s
    if top && !g.loops.isEmpty then
      if let some row := product g s then
        products? := some ((products?.getD f.body).set! i row)
        s := row.toSubstring.drop g.indent
    let heads? := if top && !literalKind s g.bindings.contains then some (suppliedHeads s g.bindings.contains) else none
    let fields? := if privateBody || g.fields?.isSome then none
      else projectedFields? f.body i s (heads?.getD []) g.bindings fun key => (catalog key).map (·.name)
    let declared := top &&
      (Source.codesHead s || Source.projectedCollection s || Source.staticTable s || Source.Headers.productHead s)
    if declared || heads?.isSome then
      earlier := earlier.map (sibling f g parent defs i s declared fields?.isSome heads?)
    let some op := if privateBody then
        if g.assembly && Source.AssemblyText.header s then some "instructions"
        else control? s.trimLeft <|>
          if candidates.contains i || !g.assembly && continuedHead s.trimLeft g.bindings.contains then some "for" else none
      else if Source.RowHead.begins (Source.RowHead.bare s) ["asm","fn"] then some "asm" else
      if worker s then some "worker" else if fields?.isSome then some "project" else
      if Source.Bodies.isNamespace s then some "namespace" else control? s | continue
    let (next,.ok tokens) := if privateBody && !g.assembly && op == "for" then
        columnHeader f.file f.firstLine f.body i g.bindings.contains
      else
        let (next,raw) := f.selector i
        (next,raw.map Frame.rowTemplate) | continue
    if op == "let" then
      let .ok (key,c) := Frame.StaticWord.binder f.file tokens 0 | continue
      let name := Frame.Family.unbraced key
      let input := expression (tokens.extract c.pos tokens.size)
      let prior := words.getD parent []
      words := words.insert parent ((i,name,input) :: prior)
      if privateBody then clauses := (i,.bind parent key input) :: clauses
      let fixed := if privateBody && !f.statements then g.fixed else g.fixed.map fun env =>
        -- Substitution can rename this binder before a later reference
        -- resolves to the caller's column. A fixed argument stays local.
        if privateBody && openNames.get.contains key then env.insert key key else
        let env := if privateBody && !(Vive.Text.hasPair input ':') then
          g.guardValues issue? f.parameters identity.get env input else env
        let value? := if privateBody && g.canSplice openNames tokens c.pos then none else
          match Frame.FamilyDirective.readTokens f.file tokens env (guardBooks g earlier catalog publicName input) none #[] with
          | .ok (.binding _ v) => some v
          | _ => none
        let value? := value? <|> if privateBody then (g.aliasTruth? f prior tokens c.pos).map toString else none
        -- An unresolved private word keeps its exact spelling. A braced
        -- binder can also supply the plain hole. Leave that slot open
        -- so the hole cannot fall back to an unrelated quoted constant.
        if privateBody then
          let env := if key.front != '{' then env else
            let slot := Frame.Family.roleKey key
            env.insertIfNew slot slot
          env.insert key (value?.getD key)
        else value?.elim (env.erase key) (env.insert key)
      groups := groups.set! parent {g with
        fixed,bindings := g.bindings.insert name name
        definitions := if privateBody then g.definitions else g.definitions.push (key,input)}
      continue
    let selector := match op with
      | "for" => ""
      | "instructions" => op
      | "project" => " ".intercalate (Source.lineTokens s)
      | "namespace" => expression (tokens.map fun t => {t with text := namePattern g.bindings.contains t.text})
      | _ => expression tokens
    let first := Frame.FamilyBody.next f.body Frame.FamilyBody.content next
    let some line := f.body[first]? | continue
    let indent := Frame.FamilyBody.padding line
    unless indent > g.indent do continue
    let stop := Frame.FamilyBody.nextStart f.body
      (fun row => Frame.FamilyBody.content row && Frame.FamilyBody.padding row < indent) first
    if op == "worker" && !workerBodies &&
        !f.body.any (fun row => (control? row.toSubstring.trimLeft).isSome) first stop then continue
    let prior := words.getD parent []
    let predicate? := if op != "if" then .pure none else Thunk.mk fun _ =>
      g.predicate f prior tokens 2
    let test? := if op != "if" then .pure none else Thunk.mk fun _ =>
      let books := guardBooks g earlier catalog publicName selector
      let qualified := Vive.Text.hasPair selector ':'
      let inputs := if qualified then {} else identity.get
      let (env,check) := guardChoice f.file g inputs tokens books
      let env := if privateBody && !qualified then g.guardValues issue? f.parameters inputs g.fixed.get selector else env
      let value := if privateBody && g.canSplice openNames tokens 2 then none else check env
      if privateBody && value.isNone then predicate?.get.bind truth? else value
    let scope : Scope :=
      {parent,indent,selector,site := i,test?,predicate?,fixed := g.fixed,
       filtered := g.filtered || op == "if" || op == "else",
       body? := if op == "asm" || op == "worker" then some i else g.body?,
       assembly := op == "asm" || g.assembly,
       bindings := g.bindings,loops := g.loops,selected? := g.selected?,inherited? := g.inherited?,scalarRows := g.scalarRows,
       fields? := fields? <|> g.fields?}
    let previous := earlier
    let siblings := fun product =>
      let names := previous.get.definite.fold (init := #[]) fun out (k,fields) d =>
        if product == fields && d.after ≤ i then out.push k else out
      previous.get.possible.foldl (init := names) fun out (_,key,field,ds) =>
        if product == field && !out.contains key && ds.get.any (·.after ≤ i) then out.push key else out
    let choose := fun (key : String) (product : Bool) (c : Collection) =>
      if c.argument || key.front == '{' || identity.get.contains (key.takeWhile (· != '.')) then c else
      (previous.get.definite[Frame.Family.rowSource c.name product]?).elim c fun d =>
        if d.after > i then c else
        if d.inputs.any fun n => previous.get.definite.contains (n,true) then
          {c with scope := {codes := previous.get.book.get.codes,bindings? := some {}}}
        else {c with scope := d.scope.get}
    let possible := fun name product => previous.get.candidates i name product
    let some (scope,range) := if op != "for" then some (scope,false) else
      scope.loop openNames publicName issue? f tokens (fun k p => (catalog k).map (choose k p))
        (fun ls k p => (catalogs siblings ls k p).map (choose k p)) possible | continue
    for j in [next:stop] do sites := sites.set! j groups.size
    if scope.body?.isSome then clauses := (i,.enter groups.size op range) :: clauses
    groups := groups.push scope
  if !fragment && groups.size == 1 && groups[0]!.definitions.isEmpty then return {issued := earlier}
  let all : Scopes := {groups,sites,words,clauses,products?,issued := earlier}
  if !f.statements || !f.parameters.any (!·.input.captured) then return all
  let calls := Core.deferredIndex fun _ => groups.map fun g => Core.deferredIndex fun _ => g.guardCalls f issue? identity.get
  let mut arms : Std.HashMap (Nat × Option Nat × String) Nat := {}
  let mut changed := groups
  for g in groups, i in [:groups.size] do
    if g.loops.isEmpty || Frame.FamilyDirective.control? g.selector.toSubstring != some "if" then continue
    -- Equal tests see the same lexical columns until another static
    -- word binds in their enclosing block. Share their guard decision.
    let bound? := (words.getD g.parent []).find? fun w => w.1 < g.site
    if bound?.isNone && g.loops.tail.isEmpty then continue
    let key := (g.parent,bound?.map Prod.fst,(Frame.FamilyBody.group f.body g.site true).2)
    let (prior?,index) := arms.getThenInsertIfNew? key i
    arms := index
    if let some j := prior? then
      let sameArm? := if words.contains i || words.contains j then none else some j
      changed := changed.set! i {g with test? := changed[j]!.test?,sameArm?}
      continue
    let entries := fun (columns : List Nat) =>
      let locals := (words.getD g.parent []).filterMap fun (line,k,_) =>
        let name := Frame.Family.roleKey k
        if columns.contains line && g.overlapsColumn name then some name else none
      if !locals.isEmpty then groups[g.parent]!.guardCalls f issue? identity.get locals
      else calls.get[g.parent]?.elim #[] Thunk.get
    let test? := g.test?.map fun v => v.bind (all.fixedArm f g entries)
    changed := changed.set! i {g with test?}
  return {all with groups := changed}

/-- Restore protection on a literal root. A syntax input may instead
    supply a different catalog, including one with the same prefix. -/
def writtenRoot (root key : String) :=
  if root.front != '`' then key else
  let literal := Source.labelName root
  if key == literal then root else
  if key.startsWith (literal ++ ".") then root ++ key.drop literal.length else key

/-- Keep selectors symbolic through stored roles and signatures.
    `Book::key` is literal. `Book::{key}` substitutes the selected key. -/
private def symbolicRow (text : String) (bindings : Frame.Substitution.Bindings) : String := Id.run do
  let bind := fun s => Frame.Substitution.text s bindings
  let .ok raw := lex "" text 1 | return bind text
  let ts := Frame.rowTemplate raw
  let mut end_ := 0
  let mut out := ""
  for i in [:ts.size] do
    let start := ts[i]!.column-1
    if start < end_ then continue
    let some ref := Frame.CodeLabel.written? ts[i]!.text ts (i+1) 2 | continue
    let j := i + ref.extra
    let field := if ts[j+1]?.any (·.text == ".") then ts[j+2]? else none
    let name := namePattern bindings.contains (writtenRoot ts[i]!.text ref.family)
    out := out ++ bind ((text.drop end_).take (start-end_)) ++ name ++ "::" ++ ref.member ++
      field.elim "" (fun t => "." ++ t.text)
    end_ := (field.getD ts[j]!).endColumn-1
  return out ++ bind (text.drop end_)

def Scopes.line (g : Scopes) (f : Frame.DeclarationFamily) (identity : Thunk Frame.Substitution.Bindings)
    (i : Nat) (s : String) :=
  let scope := g.at? i
  let indent := scope.elim f.indent (·.indent)
  let text := if s.contains '{' then
    let bindings := scope.elim identity.get (·.bindings)
    if Vive.Text.hasPair s ':' || s.contains '.' then
      symbolicRow (s.drop indent) bindings
    else (f.row i bindings).text.drop (indent - f.indent)
    else s.drop indent
  if (g.columns? (i+1)).isSome then text else literalHeader text

def dataHead (row : Substring) :=
  Source.Headers.productHead row || Source.codesHead row || Source.staticTable row ||
    Source.projectedCollection row || Source.RowHead.begins (Source.RowHead.bare row) ["frame"]

def fieldSources (text : String) : List String :=
  if !text.contains '.' then [] else
  (Source.tokens text).filterMap fun word =>
    if word.startsWith ".." && word.contains ':' then some ((word.drop 2).takeWhile (· != ':')) else none

/-- Keep a spread symbolic when its name needs substitution or the
    ordinary declaration reader has not seen its projected supplier. -/
def Scopes.symbolicFields (g : Scopes) (source : Array String) (site : Nat) :=
  Source.Headers.productHead source[site]!.toSubstring.trimLeft &&
    (declarationRows source site true).any fun s => (fieldSources s).any fun key =>
      key.contains '{' || (g.earlier? site (Source.labelPath key)).any (·.deferredFields)

/-- The target, cells or implementation are checked after instantiation. -/
def deferredHead (row : Substring) :=
  let bare := (Source.RowHead.after? row "pub").getD row
  ["table","map","bind","method","extern","ambient"].any (Frame.FamilyDirective.starts bare) ||
    Source.RowHead.begins bare ["asm","proc"] || Frame.Interface.starts bare

private def memberTypes (words : List String) : String × List String :=
  match (Source.recordModifiers words).2.2 with
  | ["type",name,"=",ty] => (name,[ty])
  | ["static","table",name] => (name,[])
  | _ :: name :: rest =>
    let members := Source.recordMembers rest
    let types := members.fields.filterMap fun w =>
      (Source.annotation? w).map fun (_,ty) => Vive.Text.before ty '='
    (name,members.anchor.toList ++ types)
  | _ => ("",[])

def dataTypes (d : Source.Declaration) := memberTypes d.header.words

/-- A bare cell in an annotated column can substitute a parameter.
    Keep its interpolation when qualification supplies the catalog.
    A written `Book::key` still selects the literal member `key`. -/
def symbolicCells (source : Array String) (bound : String → Bool) (d : Source.Declaration) : Source.Declaration := Id.run do
  if (Frame.CodeColumns.schema? d).isNone || !source[d.body[0]!.number-1]!.contains '<' then return d
  let rows := declarationRows source (d.header.number-1) true
  let words := Source.catalogWords rows[0]!.toSubstring.trimLeft
  let words := if words.head? == some "static" then words.tail else words
  let cells := (Frame.CodeLookup.capture "" rows 0 words).body
  let body := d.body.mapIdx fun i row =>
    if i == 0 then row else
    let items := (cells[i]?.map (·.words)).getD []
    let values := row.words.zipIdx.map fun (raw,j) => Id.run do
      let some key := items[j]? | return raw
      if key.contains ':' then return raw
      let some ref := Frame.CodeLabel.joined? raw | return raw
      let member := if key.contains '{' then key else if bound key then "{" ++ key ++ "}" else ref.member
      return ref.family ++ "::" ++ member ++ (if ref.read == .mask then ".mask" else "")
    {row with content := .text values}
  return {d with body}

/-- Compare fixed ends when both column spellings contain holes. -/
private def possibleLabel (a b : String) :=
  if !a.contains '{' then composedWord b a else
  if !b.contains '{' then composedWord a b else
  let left := fun (x y : String) => x.startsWith (y.takeWhile (· != '{'))
  let right := fun (x y : String) => x.endsWith (y.toSubstring.takeRightWhile (· != '}')).toString
  (left a b || left b a) && (right a b || right b a)

/-- Resolve a repeated input at the heading and read together. A
    partially supplied row retains its own open components. -/
def IssuedField.accepts (f : IssuedField) (book key field : String) : String → Bool :=
  let pattern := f.catalog ++ "::" ++ f.column ++ " " ++ book ++ "::" ++ field
  let row? := f.rows?.map fun rows =>
    let eligible := fun (known : List (String × String)) =>
      let bind := fun (name : String) => known.foldl (fun (s : String) (k,v) => s.replace k v) name
      let read := bind key
      rows.any fun row =>
        let name := bind row
        name == read || possibleLabel name read
    let check := slotFilter? pattern fun k => some fun earlier v => eligible ((k,v)::earlier)
    check.getD fun _ => eligible []
  fun name =>
    let pair := name ++ " " ++ name
    (choices pattern fun _ => #[pair]).contains pair && row?.all (fun check => check pair)

/-- An instance can spell out an interpolated column label or compose
    a literal one. Complete unambiguous overrides in their authored order.
    An open label can select several columns, each with its own default. -/
private def overrideCells (fields values : List String) : List String × List (String × String) :=
  if !fields.any (·.contains '=') || !values.any (·.contains ':') then (values,[]) else
  let labels := (Frame.CodeColumns.constants fields.tail).filterMap fun (key,v) =>
    v.map fun _ => (key.takeWhile (· != ':'),key)
  values.foldr (init := ([],[])) fun word (tail,other) => Id.run do
    let keep := (word :: tail,other)
    if word.front == '"' then return keep
    let some (name,arg) := Source.annotation? word | return keep
    if arg.startsWith ":" then return keep
    let options := if let some col := labels.find? (·.1 == name) then [col]
      else labels.filter fun (key,_) => possibleLabel key name
    let item :: rest := if arg.isEmpty then tail else arg :: tail | return keep
    match options with
    | [] => return keep
    | [(label,_)] => return ((label ++ ":") :: item :: rest,other)
    | _ => return (rest,options.map (fun (_,col) => (col,item)) ++ other)

/-- Defaults, grouped members and schema shorthand all select the
    catalog named in the column, even for fragment-supplied members. -/
def projectedCells (fields : List String) (keys : Frame.Substitution.Bindings) (values : List String) :
    List String := Id.run do
  unless fields.any (·.contains '<') do return []
  -- An open option can also spell a group of required columns.
  if fields.length > values.length &&
      (Frame.CodeColumns.constants fields).countP (·.2.isNone) > values.length then return []
  let schema : Source.Line := ⟨1,.text fields,none,1⟩
  let (values,other) := overrideCells fields values
  let row := {schema with content := .text values}
  let rows := Frame.CodeColumns.complete (Frame.CodeColumns.annotate #[schema,row])
  let role := fun (field : String) =>
    let ty := (field.dropWhile (· != ':')).drop 1
    if ty.contains '{' || ty.contains '`' then some (Frame.CodeColumns.familyRole (((ty.dropWhile (· != '<')).drop 1).dropRight 1)) else
    (Frame.CodeColumns.storage ty).2
  let mut terms := []
  let groups := rows[0]!.words.tail.map role
  let others := other.map fun (col,item) => (role col,item)
  for data in rows.extract 1 rows.size do
    let cells := data.words.tail
    if cells.length != groups.length then continue
    for (group,key) in groups.zip cells ++ others do
      let some (name,mask) := group | continue
      let key := if keys.contains key then "{" ++ key ++ "}" else key
      let key := if mask then (if key == "0" then "[]" else key ++ ".mask") else key
      terms := (name ++ "::" ++ key) :: terms
  return terms

private def declarationKey (row : String) :=
  let raw := (Source.nominalHeader (Source.tokens row)).2
  let words := (Source.recordModifiers raw).2.2
  words[if words.head?.any (["asm","policy","static"].contains ·) then 2 else 1]?.getD ""

/-- Preserve the boundary in a composed name such as `{op}_bytes`.
    A literal `op_bytes` would publish a different name. -/
private def spelling (bound : String → Bool) (key name : String) := Id.run do
  unless key.contains '{' do return name
  let root := name.takeWhile (· != '<')
  return namePattern bound key ++ name.drop root.length

private def expanded (d : Source.Declaration) : Source.Declaration := Id.run do
  let kind :: _ :: tail := (Source.recordModifiers d.header.words).2.2 | return d
  unless ["record","resource","variant"].contains kind do return d
  let m := Source.recordMembers tail
  if m.fields.contains "(" || !m.fields.any (Source.RecordMembers.bare · true) then return d
  let first := d.header.words.length - m.fields.length - m.derives.length
  let fields := if kind == "variant" then
      "=" :: List.intercalate ["|"] (Core.Syntax.Variants.declaredArms m.fields)
    else m.productFields
  let words := d.header.words.take first ++ fields ++ m.derives
  return {d with header := {d.header with content := .text words}}

private def typeSpacing (s : String) :=
  if !s.contains '<' || !s.any Char.isWhitespace then s else
  ["<",",",">"].foldl (fun ty sep => sep.intercalate ((ty.splitOn sep).map (·.trim))) s

private def dataText (display : String → String) (d : Source.Declaration) : String := Id.run do
  let name := (dataTypes d).1
  let words := ((expanded d).nominalWords.replace name (display name)).map typeSpacing
  if d.header.words.head? == some "codes" && (Frame.CodeColumns.schema? d).isNone then
    if let .ok group := Frame.CodeGroup.read d then
      let labels := group.members.toList.map fun (key,n) => s!"{key}={n}"
      return " ".intercalate (words ++ ["="] ++ labels)
  let rows := d.body.toList.map fun line => "  " ++ " ".intercalate line.words
  return "\n".intercalate (" ".intercalate words :: rows)

/-- The source rows and their token spelling without an inline worker body.
    Nominal dependencies and public patterns share the same reading. -/
structure Written where
  source : String
  text : Thunk String

structure Heading where
  site : Nat
  form : String
  visible : Bool
  group : Bool
  mode? : Option String
  shape : Frame.Logical.Header
  written : Written

def headingText (tokens : Array Token) :=
  let stop := (Source.Headers.coreBody? tokens).map (·.first) <|> Frame.Logical.bodyMarker? tokens
  Frame.DeclarationFamily.tokenText {path := "",tokens} (stop.getD (tokens.size-1))

private def nominalText (rows : Array String) :=
  let words := rows.toList.filter Frame.FamilyBody.content |>.map fun s =>
    " ".intercalate (Source.tokens s)
  "\n  ".intercalate words

def nominalSource (src : Array String) (site : Nat) : Written :=
  let rows := declarationRows src site true
  ⟨"\n".intercalate rows.toList,Thunk.mk fun _ => nominalText rows⟩

/-- Keep the declaration when its defaults, bounds or input splice need
    caller syntax. Exclude inline expressions and private Core bindings. -/
def pattern (source : Array String) (site : Nat) : Option (Nat × String) := do
  let row := source[site]!.toSubstring.trimLeft
  let nominal := dataHead row || Source.Headers.numericTableHead row || Frame.Interface.starts row
  let rows := declarationRows source site nominal
  if Source.projectedCollection row then return (site,projectedText rows)
  if nominal then return (site,nominalText rows)
  let tokens ← (lex "" ("\n".intercalate rows.toList) 1).toOption
  return (site,headingText tokens)

/-- Structural notation never substitutes a family constructor. -/
def boundNotation (text : String) (bound : String → Bool) :=
  if text.contains '&' && bound "ref" then true else
  if !text.contains '[' then false else
    let slice := bound "slice"
    let array := bound "array"
    (slice || array) && (text.splitOn "[").tail.any fun width =>
      if width.trimLeft.front == ']' then slice else array

/-- Placeholders can merge a generated member with a literal name.
    Keep the spelling of those members alongside the resolved shape. -/
def memberPattern? (header : Written) (env : Thunk Frame.Substitution.Bindings)
    (key := "") (label := false) : Option String := do
  let fields := fun (s : String) => if key.contains '{' then key.intercalate ((s.splitOn key).drop 1) else s
  let marked := fun s : String => s.any fun c => c == '{' || c == '`'
  let literal := fun s => boundNotation s (fun n => env.get.contains n)
  guard (label || marked (fields header.source) || literal header.source)
  let written := header.text.get
  let text := fields written
  if literal text then return written
  -- In a group `role x:word`, role can bind a name. A bare `role:word` is literal.
  if label then
    if let .ok ts := lex "" text 1 then
      for i in [1:ts.size] do
        if ts[i]!.text == ":" && env.get.contains ts[i-1]!.text then return written
  guard (marked text)
  -- Without interpolation, decoding matters only at a bindable protected name.
  if !text.contains '{' then
    let quoted := env.get.fold (fun (m : Frame.Substitution.Bindings) k _ =>
      if k.front == '{' then m else m.insert (if k.front == '`' then k else "`" ++ k ++ "`") "") {}
    guard (Frame.Substitution.text text quoted != text)
    return written
  -- Numbered slots distinguish T from {T} and survive name decoding.
  let keys := env.get.fold (fun (m : Frame.Substitution.Bindings) k _ =>
    m.insert k (marker (toString m.size))) {}
  let plain := fun s : String => if s.contains '`' then s.replace "`" "" else s
  let slots := fun s => Frame.Substitution.text s keys
  -- Keep syntax only when decoding the name changes which operand it selects.
  guard ((text.splitOn "\n").any fun s =>
    let normalized := if !s.contains '{' then s else
      if Vive.Text.hasPair s ':' then symbolicRow s env.get else Frame.Substitution.text s env.get
    let normalized := plain normalized
    normalized != s && plain (slots s) != slots normalized)
  return written

def rawSlots? (row : Substring) (bound : String → Bool := fun _ => false) : Option (List String) := do
  let head := Source.Headers.Head.read row
  guard head.slots
  let words := Source.lineTokens row
  if head.proc && Source.structuredSlots words then
    -- A family can supply the physical entry and both exit keywords.
    let can := fun literal w => w == literal || suppliedWord bound literal w
    let args := (words.drop (words.idxOf "proc" + 2)).dropWhile fun w =>
      !can "in" w && (can "cold" w || can "deadlock_free" w)
    let yes := args.tail.dropWhile (!can "ok" ·)
    guard (args.head?.any (can "in") && yes.tail.any (can "err"))
  return words

def productForms := Frame.TypeNames.dataKinds.toArray ++ #["frame","codes"]

def withKeyword (word : Substring) (form : String) :=
  let text := word.str
  text.extract 0 word.startPos ++ form ++ text.extract word.stopPos text.endPos

structure SelectedPattern where
  resolved : String
  written : String
  inherits : Bool := false

/-- For type discovery a spread is one typed field. Its labels are
    reviewed separately, including when the caller selects its source. -/
def defaultFields? (ctx : Source.Headers.Context) (defaults : Frame.PlaceTypes)
    (text : String) : Option SelectedPattern := do
  let fields := (fieldSources text).foldl (fun s key => s.replace (".." ++ key ++ ":") "field:") text
  let row := ({} : Source.Rows.Cursor).row fields
  let read := fun (defaults : Frame.PlaceTypes) => do
    let (_, .group _ ds) ← (ctx.plan {defaults} row).toOption | none
    ds[0]?
  let d ← read defaults
  -- Keep the selected keyword and authored fields. Review the inherited
  -- type separately at its setting, before either spelling is normalized.
  return ⟨text,text,(read {}).map dataTypes != some (dataTypes d)⟩

private def completeColumns (ctx : Source.Headers.Context) (text : String) :=
  let first := ({} : Source.Rows.Cursor).row text
  let (_,d) := Source.Headers.codeDeclaration text first.after (ctx.line first)
  let items := Frame.CodeColumns.complete (Frame.CodeColumns.annotate d.body)
  let arity := items[0]?.elim 0 (·.words.length)
  items.all (fun row => row.words.length == arity) 1

/-- An input can supply a declaration keyword. Recover field and slot
    types under the selected word and keep its authored spelling.
    Read indented rows only for declarations, never a worker body. -/
def selectedPattern? (body : Array String) (site keyword : Nat) (tokens : Thunk (Array Token))
    (choose : Nat → Array String → Option String) (bound : String → Bool)
    (ctx : Thunk Source.Headers.Context) (defaults : Frame.PlaceTypes) : Option SelectedPattern := Id.run do
  let row := body[site]!.toSubstring.trimLeft
  let next := fun (s : Substring) => (s.dropWhile (!·.isWhitespace)).trimLeft
  let firstWord := Nat.repeat next keyword row
  let start := keyword
  let word := fun n => (tokens.get[n]?.map Token.text).getD ""
  let modifier := fun n => let key := word n; if bound key then "" else key
  let form := modifier keyword
  let keyword := if productAccess.contains form && !opaqueName form (next firstWord) then keyword+1 else keyword
  let keyword := if modifier keyword == "mobile" then keyword+1 else keyword
  let is_ := fun n key => (choose (keyword+n) #[key]).isSome
  let token := fun n => word (keyword+n)
  -- An arrow after the input group rules out a raw in/ok/err header.
  if token 2 == "(" && (Frame.Logical.afterInputs? tokens.get (keyword+2)).any
      (fun i => tokens.get[i]?.any (fun t => t.text == "->" || t.text == "=>")) then return none
  let tail := Nat.repeat next (keyword-start) firstWord
  let head := fun (form : String) (words : Nat) =>
    let last := if words == 2 then next tail else tail
    let end_ := (last.takeWhile (!·.isWhitespace)).stopPos
    let form := if keyword == start then form else
      " ".intercalate (((tokens.get.extract start keyword).toList.map Token.text) ++ [form])
    let form := if start == 0 then form else "pub " ++ form
    withKeyword {row with stopPos := end_} form
  let rows := Thunk.mk fun _ => declarationRows body site true
  let first : Thunk (Option String) := Thunk.mk fun _ =>
    body[Frame.FamilyBody.next body Frame.FamilyBody.content (site+1)]?.filter
      (fun s => Frame.FamilyBody.padding s > Frame.FamilyBody.padding body[site]!)
  let firstRow := first.map (·.map fun s => Source.lineTokens s.toSubstring)
  let schema := fun (ws : List String) =>
    ws.head?.any (fun key => key == "columns" || suppliedWord bound "columns" key) &&
      ws.tail.head?.all columnName
  let indented := Thunk.mk fun _ => first.get.any (·.contains ':') &&
    firstRow.get.any (fun ws => schema ws && ws.any (·.contains ':'))
  let columns := fun n => selectedColumns (Source.catalogWords (head "codes" n).toSubstring.trimLeft) bound
  let options := fun n =>
    if token (n+1) == "<eof>" then is_ n "c" && firstRow.get.any schema else
    (choose (keyword+n) #["lookup","columns","c"]).isSome && headingName (token (n+1))
  if let some form := choose keyword #["proc","method"] then
    -- Each group ends in a typed column. A generic slot before
    -- physical exit masks alone does not establish a schema.
    let typed := fun (fields : List String) =>
      (Frame.CodeColumns.constants fields.tail).getLast?.any (·.1.contains ':')
    let layout := fun n => options (n+1) &&
      (indented.get || (columns n).head?.any typed)
    let catalog := (row.contains ':' || indented.get) &&
      (is_ 0 "codes" && layout 1 || is_ 0 "static" && is_ 1 "codes" && layout 2)
    unless catalog do
      let group := (declarationRows body site false).set! 0 (head form 1)
      if let some (_,text) := pattern group 0 then
        if (rawSlots? text.toSubstring bound).isSome then
          return some {resolved := text,written := headingText tokens.get}
  if start > 1 || tokens.get.any (fun t => t.text == "->" || t.text == "=>") then return none
  let data := fun form n => nominalText (rows.get.set! 0 (head form n))
  let accept := fun text => (ctx.get.plan {} (({} : Source.Rows.Cursor).row text)).isOk
  let full := fun text => some ({resolved := text,written := nominalText rows.get} : SelectedPattern)
  if is_ 0 "static" && headingName (token 2) && (token 3 == "<eof>" || token 3 == "=" || options 3) then
    for kind in ["table","codes"] do
      unless is_ 1 kind do continue
      let text := data (if kind == "codes" then kind else "static table") 2
      if options 3 || token 3 == "=" || firstRow.get.any schema ||
          rows.get.any (fun s => (control? s.toSubstring.trimLeft).isSome) 1 ||
          accept text then return some {resolved := text,written := projectedText rows.get}
  if is_ 0 "table" then
    let supplied := fun (s : String) => bound s || s.contains '{'
    if let some items := firstRow.get then
      let cell := fun (s : String) =>
        s.front.isDigit || s.front == '-' || Core.ByteLiterals.quoted s || Core.ByteLiterals.packed s || supplied s
      let typed := (choose (keyword+2) #["u8","u16","u32","u64","word","f32","f64"]).isSome
      if token 2 == "<eof>" && schema items || typed && (token 3 == "<eof>" || is_ 3 "offsets") && items.all cell then
        return full (data "table" 1)
  if is_ 0 "codes" && options 2 then
    -- With two caller-selected words this can also be a compact
    -- worker header. Check an ambiguous inline column schema.
    let worker := keyword == 0 && is_ 0 "pub" && (choose 1 #["fn","proc"]).isSome
    if worker && !tokens.get.any (·.text == "columns") 3 && !indented.get then
      let book := "codes " ++ token 1
      let read := fun name => nominalText (rows.get.set! 0 name)
      let choices := columns 1
      let possible := if choices.isEmpty then accept (read book) else
        choices.any fun fields => completeColumns ctx.get (read (book ++ " " ++ " ".intercalate fields))
      unless possible do return none
    return full (data "codes" 1)
  let some form := choose keyword productForms | return none
  if defaults.defaultType.isSome then
    for kind in ["record","variant"] do
      unless is_ 0 kind && (token 2 != "=" || kind == "variant") do continue
      if let some p := defaultFields? ctx.get defaults (data kind 1) then
        if token 2 != "=" || p.inherits then return some {p with written := nominalText rows.get}
  if token 2 == "=" then
    if is_ 0 "type" then return full (data "type" 1)
    if is_ 0 "codes" then return full (data "codes" 1)
  let text := data form 1
  if !text.contains '\n' then return some {resolved := text,written := headingText tokens.get}
  for kind in productForms do
    unless is_ 0 kind do continue
    let lines := data kind 1
    -- A computed spread can prevent the ordinary field reader from
    -- resolving the declaration until the caller supplies its source.
    if accept lines || (kind == "record" || kind == "variant") &&
        (fieldSources lines).any (fun key => bound key || key.contains '{') then return full lines
  return none

/-- An explicit annotation can still name a private type when a different
    part of the heading needs caller syntax. -/
def patternTypes (text : String) (bindings : Frame.Substitution.Bindings) : String × List String := Id.run do
  let text := if bindings.isEmpty then text else Frame.Substitution.text text bindings
  if dataHead text.toSubstring then
    -- A header can declare traits before its indented fields.
    let words := if !text.contains '\n' then Source.tokens text else
      (text.splitOn "\n").flatMap fun row => (Source.tokens row).takeWhile (· != "derive")
    let (name,types) := memberTypes (Source.nominalHeader words).2
    return (name,types.map Frame.TypeNames.expandNotation)
  if text.startsWith "bind " || text.startsWith "impl" then
    let args := fun spec =>
      ((Core.TypeExpr.applicationArgs spec (Source.Targets.name spec)).toOption.getD []).map Frame.TypeNames.expandNotation
    match Source.tokens (text.takeWhile (· != '\n')) with
    | ["bind",spec,target] => return (target,args spec)
    | [decl,spec,"for",receiver] => return (decl,Frame.TypeNames.expandNotation receiver :: args spec)
    | _ => pure ()
  if let some words := rawSlots? text.toSubstring then
    if let .ok p := Source.Declaration.parseProcedure {header := ⟨1,Source.visibleHeader words,none,1⟩} then
      return (p.name,(frameTypes p.frame true).map Frame.TypeNames.expandNotation)
  -- Supplied clause words can delay whole-signature parsing. A written
  -- physical field still names its layout or scalar type.
  let head := Source.Headers.Head.read text.toSubstring
  let mut slots := []
  if head.slots then
    for w in (Source.lineTokens head.worker).drop 2 do
      match Source.Signature.field w .place with
      | .ok (.slot f) => if let some ty := f.type then slots := Frame.TypeNames.expandNotation ty :: slots
      | .ok (.group n) => slots := n :: slots
      | _ => pure ()
  let .ok tokens := lex "" text 1 | return (declarationKey text,slots.reverse)
  -- Skip supplied modifiers before normalizing adjacent typed groups.
  let first := Id.run do
    for i in [Frame.Logical.argumentStart tokens:tokens.size] do
      let t := tokens[i]!.text
      if t == "(" || t == ":" then return i
    return tokens.size
  let tokens := Frame.Logical.Direct.finish tokens first
  let mut out := slots
  let read := Frame.Logical.annotation (")" :: "!" :: "->" :: Frame.Logical.headerEnd)
  for i in [:tokens.size] do
    unless tokens[i]!.text == ":" do continue
    if let .ok (some ty,_) := Pass.finish read {path := "",tokens,pos := i} then out := ty :: out
  let name := if Frame.Logical.isDefaults tokens then "" else declarationKey text
  return (name,if slots.isEmpty then out.reverse else Analysis.unique out.reverse)

structure Generated where
  scopes : Scopes := {}
  headers : Array Heading := #[]
  data : Array (Source.Declaration × Written) := #[]
  frames : Array (Nat × FrameSyntax.Frame × Written) := #[]
  patterns : Array (Nat × String) := #[]

private structure Declarations where
  headers : Array Json := #[]
  frames : List (String × Json) := []
  data : Array String := #[]
  patterns : Array String := #[]
  selections : List Json := []
  deriving Inhabited

private def Declarations.addTo (d : Declarations) (row : Json) (defs : Array (String × String)) : Json := Id.run do
  let mut out := row
  unless defs.isEmpty do
    out := out.setObjVal! "bindings" (toJson (defs.map fun (key,input) => "static " ++ key ++ " := " ++ input))
  unless d.headers.isEmpty do out := out.setObjVal! "headers" (.arr d.headers)
  unless d.frames.isEmpty do out := out.setObjVal! "frames" (Json.mkObj d.frames)
  unless d.data.isEmpty do out := out.setObjVal! "data" (toJson d.data)
  unless d.patterns.isEmpty do out := out.setObjVal! "patterns" (toJson d.patterns)
  unless d.selections.isEmpty do out := out.setObjVal! "selections" (toJson d.selections)
  return out

def Generated.report (issued : Generated) (row : Json) (f : Frame.DeclarationFamily) (spell : Frame.TypeNames)
    (labels : SignatureNames := {}) : Json × List String := Id.run do
  let ⟨g,headers,data,frames,patterns⟩ := issued
  if !g.active && headers.isEmpty && data.isEmpty && frames.isEmpty && patterns.isEmpty then return (row,[])
  let f := g.declarations f
  let bound := fun site key => (g.at? site).elim (f.names.contains key) (·.bindings.contains key)
  let identity := placeholders f
  let names := fun site header label =>
    let text := f.body[site]!
    let key := if !text.contains '{' then "" else
      (declarationKey text).takeWhile fun c => c != '<' && c != ':' && c != '('
    let values := Thunk.mk fun _ => (g.at? site).elim identity.get (·.bindings)
    (spelling (bound site) key,(memberPattern? header values key label).map (site,·))
  let mut output : Array Declarations := Array.replicate (max 1 g.groups.size) {}
  let mut patterns := patterns
  let mut captured := []
  for ⟨site,form,visible,inputs,mode,h,header⟩ in headers do
    let .ok (name,fields,fixed) := headerFields h spell labels | do
      patterns := patterns.push (site,header.text.get)
      continue
    -- A worker can splice a group without inheriting a whole signature.
    captured := fixed ++ captured
    let label := h.declaration.procedure.get!.frame.formals.any fun p => bound site p.name
    let (display,syntax?) := names site header label
    if let some row := syntax? then patterns := patterns.push row
    let name := display name
    let name := if inputs then Frame.Logical.publicKey name else name
    let json := Json.mkObj <| [("name",toJson name),("header",toJson form),("public",toJson visible)] ++
      Json.opt "arithmetic" mode ++ fields
    output := output.modify (g.sites[site]?.getD 0) fun d => {d with headers := d.headers.push json}
  for (decl,header) in data do
    let site := decl.header.number-1
    let members := (Source.recordModifiers decl.header.words).2.2.drop 2
    let label := members.any fun w => w.contains ':' && bound site (Source.memberName (w.takeWhile (· != ':')))
    let (display,syntax?) := names site header label
    if let some row := syntax? then patterns := patterns.push row
    let group := g.sites[site]?.getD 0
    output := output.modify group fun d => {d with data := d.data.push (dataText display decl)}
  for (site,frame,header) in frames do
    let (display,syntax?) := names site header (frame.fields.any fun field => bound site field.name)
    if let some row := syntax? then patterns := patterns.push row
    -- The instantiating file owns the layout and can name even unexposed fields.
    let names := toJson (frame.fields.map (·.name))
    let visible := Source.RowHead.begins f.body[site]!.toSubstring.trimLeft ["pub"]
    let layout := (Compiler.frameLayout frame).setObjVal! "names" names
    let item := (display frame.name,layout.setObjVal! "public" (toJson visible))
    output := output.modify (g.sites[site]?.getD 0) fun d => {d with frames := item :: d.frames}
  for (site,text) in patterns.qsort (fun a b => a.1 < b.1) do
    output := output.modify (g.sites[site]?.getD 0) fun d => {d with patterns := d.patterns.push text}
  for j in [1:g.groups.size] do
    let i := g.groups.size - j
    let scope := g.groups[i]!
    unless scope.visible do continue
    if scope.fields?.isSome && g.groups[scope.parent]!.fields?.isNone &&
        output[i]!.selections.isEmpty && scope.definitions.isEmpty then continue
    let entry := Json.mkObj <| [("selector",toJson scope.selector)] ++ Json.opt "rows" scope.rows?
    let entry := if scope.collections.isEmpty then entry else
      entry.setObjVal! "collections" (Json.mkObj (scope.collections.map fun (name,rows) => (name,toJson rows)))
    let item := output[i]!.addTo (scope.addUses entry) scope.definitions
    output := output.modify scope.parent fun d => {d with selections := item :: d.selections}
  let root := g.groups[0]?
  let row := root.elim row (·.addUses row)
  return (output[0]!.addTo row (root.elim #[] (·.definitions)),captured)

end Vive.Surface.Driver.TemplateDeclarations
