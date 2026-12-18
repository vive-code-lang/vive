-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Surface.Frame.Family.Arguments
import Vive.Surface.Frame.Family.Block

/-! Resolve named invocations and fill defaults in lexical order. -/
namespace Vive.Surface.Frame.DeclarationFamily

/-- Substitute text and preserve the scope of each selected token. -/
def markedText (src : String) (env : Substitution.Bindings) (keys : LocalKeys)
    (family : DeclarationFamily) (role : RowRole) :=
  let file := family.file
  let statement? := family.statement?
  -- Only earlier inputs are visible when spelling and marking an operand.
  let scope := {source := src, keys := keys.filter fun key _ => env.contains key : LocalRow}
  let row := Substitution.scan src env 0 0 ⟨"",{number := 0,fragment := statement?.map fun _ => scope}⟩
  let origin := {row.origin with file := some file, statement?, caller := env, fragment := some scope, role}
  let ts := (lex "" row.text 0).toOption.getD #[]
  -- A default expression may introduce a second name after the first
  -- input mark. Earlier supplied components keep their own issuers.
  let defaults := statement?.isNone && (role matches .default)
  let path := ts[0]?.any fun t => placeWord t.text
  let typed := (inputTypes? ts 0).isSome
  let span := ts.foldl (init := (0,({} : LocalKey))) fun (depth,key) t =>
    let offset := t.column-1
    let key := tokenOrigin file key origin t offset (depth != 0)
    let key := if !defaults || offset == 0 || !(origin.token t.column matches .literal) then key else
      {key with parameters := (offset,[(family.definitionId,.selected)]) :: key.parameters}
    (indexDepth path typed depth t,key)
  let roles := if !family.statements then span.2 else
    (Substitution.nameIssues src row).foldl (init := span.2) fun kept bad =>
      ts.foldl (fun k t => if bad.includes t then
        bad.note family.definitionId k (t.column-1) else k) kept
  let opening? := (Family.openingSite? {path := file,tokens := ts} (ts.size-1)).bind fun site =>
    roles.modules.lookup (site.column-1)
  (row.text,{roles with opening?})

def preceding (f : DeclarationFamily) (bindings : Substitution.Bindings) (name : String) :=
  let stop := f.parameters.findIdx (·.key == name)
  f.parameters.foldl (fun e x => e.insert x.key bindings[x.key]!)
    (Std.HashMap.emptyWithCapacity stop) (stop := stop)

structure DefaultScope where
  bindings : Substitution.Bindings
  keys : LocalKeys
  values : Array Capture
  visible : Substitution.Bindings

def DefaultScope.fill (family : DeclarationFamily) (s : DefaultScope) (arg : DefaultInput) : DefaultScope :=
  let (value,roles) := markedText arg.source s.visible s.keys family .default
  let formal? := s.keys[arg.key]?
  let roles := {roles with target? := formal?.bind (·.target?) <|> roles.target?}
  match arg.captureIndex? with
  | none =>
    {s with
      bindings := s.bindings.insert arg.key value
      keys := s.keys.insert arg.key roles
      visible := s.visible.insert arg.key value}
  | some i =>
    {s with
      visible := s.visible.insert arg.key s.bindings[arg.key]!
      values := s.values.modify i fun v => {v with supplied? := some (value,roles)}}

/-- The trailing arguments or one forwarding range select consecutive
    defaults. Each sees the initialized inputs that precede it. -/
def Use.completed (u : Use) : Use :=
  let visible := u.omitted.head?.elim u.bindings (fun d => preceding u.family u.bindings d.key)
  let s := u.omitted.foldl (DefaultScope.fill u.family) ⟨u.bindings,u.keys,u.values,visible⟩
  {u with bindings := s.bindings,keys := s.keys,values := s.values}

def Use.defaulted (u : Use) : Std.HashSet String :=
  u.omitted.foldl (init := {}) fun keys d => keys.insert d.key

def collect (origin : Option RowOrigin) (u : Use) (x : Operand) : Use := Id.run do
  let bindings := u.bindings.insert x.key x.text
  let omitted := if x.begin_.pos == x.last.pos then
      ⟨x.key,x.text,if x.input.captured then some u.values.size else none⟩ :: u.omitted
    else u.omitted
  if let some v := x.capture? then return {u with bindings,omitted,values := u.values.push v}
  let origin := origin <|> if Family.pathCell x.text || x.text.endsWith ">" then some {number := x.site.line} else none
  let roles := origin.elim {} fun row => x.supplied?.getD (originSpan row x.begin_ x.last.pos).2
  -- An empty role still identifies the caller. A private wrapped
  -- declaration with the same letters cannot supply its origin.
  let keys := u.keys.insert x.key {roles with declared := false}
  return {u with bindings,keys,omitted}

/-- Record the issuing input before a local row can shadow its spelling. -/
def Use.selectedInputs (u : Use) :=
  let issuer := u.family.definitionId
  let keys := u.keys.map fun _ key =>
    let use := (issuer,OperandUse.selected)
    let earlier := (key.parameters.lookup 0).getD []
    {key with parameters := (0,use :: earlier) :: key.parameters.filter (·.1 != 0)}
  {u with keys}

/-- Statement fragments emit private initializers. Declaration and
    assembly templates resolve their static arguments as the call opens. -/
def immediate (f : DeclarationFamily) :=
  (!f.statements || f.assembly) && f.parameters.any (·.input.captured)

def inputs (f : DeclarationFamily) (args : List Operand) :=
  if immediate f then args.map fun a => {a with input := .text} else args

def bound (name : String) (family : DeclarationFamily) (args : List Operand) (origin : Option RowOrigin) : Use :=
  let raw := (inputs family args).foldl (collect origin) {name,family,bindings := {}}
  let u := {raw with omitted := raw.omitted.reverse}
  -- Fragment defaults wait for capture and local names.
  if family.statements || immediate family then u else u.completed.selectedInputs

def Use.malformedDefault (u : Use) :=
  !u.family.statements && u.omitted.any fun d =>
    if !Substitution.hasNameSlots d.source then false else
    let earlier := preceding u.family u.bindings d.key
    let visible := earlier.filter fun k _ => u.family.parameters.any fun p => p.key == k && !p.input.captured
    let row := Substitution.scan d.source visible 0 0 ⟨"",{number := 0}⟩
    (Substitution.nameIssues d.source row).any (!·.hyphen)

def writtenName (name : Token) : Option LocalMark → Token
  | some {width, spelling? := some key} =>
    {name with text := Source.labelName key ++ name.text.drop width}
  | _ => name

/-- Resolve complete fragment inputs before substituting any body row. -/
def Use.fragmentKeys (u : Use) (fs : TemplateScope) (root : String) : Except String LocalKeys := do
  let slots := u.family.fragmentInputs
  if slots.isEmpty then return u.keys
  let actual := if u.family.statements && !immediate u.family && !u.omitted.isEmpty then u.completed else u
  let mut keys := u.keys
  for key in slots do
    let marks := actual.keys.getD key {}
    let file := ((marks.modules.lookup 0).map (·.file)).getD root
    let text := actual.bindings.getD key ""
    let .ok name := readLine reference file text 1
      | throw s!"expected a complete fragment for '{key}'"
    let name := if !name.text.startsWith privateStem then name else
      let root := name.text.takeWhile (· != '.')
      writtenName name ((marks.marks.lookup 0).filter (·.width == root.length))
    if let some bound := marks.target? then
      if name.text != bound.name then throw s!"expected a complete fragment for '{key}'"
      keys := keys.insert key marks
      continue
    unless (fs.at? root (some file) name.text).any (·.statements) do
      throw s!"unknown fragment '{name.text}' for '{key}'"
    keys := keys.insert key {marks with target? := some ⟨file,name.text⟩}
  return keys

def Use.checkedKeys (u : Use) (fs : TemplateScope) (path : String) : Except String LocalKeys := do
  if u.malformedDefault then throw "joined inputs must form one name"
  u.fragmentKeys fs path

def Use.callKeys (u : Use) (fs : TemplateScope) (path : String) :=
  if immediate u.family then .ok u.keys else u.checkedKeys fs path

def Use.bindConstant (u : Use) (key : String) (books : BookSource) (path : String) (line : Nat) : Except String Use := do
  let ts ← lex path u.bindings[key]! line
  let key? := u.keys[key]?
  let owner? := fun (site : Site) => key?.bind fun k => k.modules.lookup (site.sourceColumn-1+site.ordinal)
  let codes := books.map fun loaded => loaded.map fun c =>
    {c with owner?, definition? := fun site => (owner? site).bind fun origin => c.declaration? origin.file}
  let tokens := ts.pop.map fun t =>
    {t with lexical := (key?.bind (·.syntaxOffsets.lookup (t.column-1))).getD t.lexical}
  let word ← StaticWord.initializer {codes} path tokens ts[0]!.toSite
  return {u with bindings := u.bindings.insert key word}

/-- Each default sees the values of the preceding formals. A repeated
    use copies a value without expanding its initializer again. -/
def Use.fillConstants (u : Use) (fs : TemplateScope) (books : BookSource) (path : String) (line : Nat) : Except String Use := do
  let mut current := u
  let mut visible := {}
  let mut pending := u.omitted
  for p in u.family.parameters do
    if let d::tail := pending then
      if d.key == p.key then
        let s := DefaultScope.fill u.family ⟨current.bindings,current.keys,#[],visible⟩ d
        current := {current with bindings := s.bindings,keys := s.keys}
        pending := tail
    if let .capture .constant := p.input then
      current ← current.bindConstant p.key books path line
    visible := visible.insert p.key current.bindings[p.key]!
  let complete := if u.family.statements then current else current.selectedInputs
  match complete.checkedKeys fs path with
  | .error reason => failAt path (Site.atPosition line 1) "S_SYNTAX" reason
  | .ok keys => return {u with bindings := complete.bindings,keys}

def Use.resolveInputs (u : Use) (fs : TemplateScope) (books : BookSource) (path : String) (line : Nat) :
    Except String Use :=
  if immediate u.family then u.fillConstants fs books path line else .ok u

def applyTemplate (families : TemplateScope) (statements : Bool) (origin : Option RowOrigin)
    (name : Token) : Parse Use := do
  let root := (← get).path
  let supplier := TemplateScope.supplier? origin name.column
  let some family := families.at? root supplier name.text | syntaxError name s!"unknown declaration family '{name.text}'"
  if family.statements != statements then syntaxError name "template used in the wrong context"
  let args ← operands family.parameters origin
  let u := bound name.text family args origin
  match u.callKeys families root with
  | .ok keys => return {u with keys}
  | .error reason => syntaxError name reason

/-- Nested calls are reread before the statement parser annotates local
    places. Only a marked private root can supply a different spelling
    for a template name. The arguments keep their private identities. -/
def target (origin : Option RowOrigin) (name : Token) : Token :=
  match origin with
  | none => name
  | some row =>
    if let some ref := row.fragmentBinding? name.column then {name with text := ref.name} else
    if row.fragment.isNone || !name.text.startsWith privateStem then name else
    let root := name.text.takeWhile (· != '.')
    writtenName name (row.privateMark? name.column root)

def call (families : TemplateScope) (statements : Bool) (origin : Option RowOrigin := none) : Parse Use := do
  let head ← peek
  expect (if statements then "expand" else "instantiate")
  requireLexical {head with lexical := head.lexical && origin.all (·.lexical head)}
  applyTemplate families statements origin (target origin (← reference))

def application (path line : String) (number : Nat) (families : TemplateScope) (statements := false) :=
  readLine (call families statements) path line number

def invoke (path : String) (r : ExpandedRow) (fs : TemplateScope) (statements := true) :=
  let site := r.origin.atCall
  let origin := if site.file.isSome || site.fragment.isSome || !site.caller.isEmpty then some site else none
  readLine (call fs statements origin) path r.text r.origin.number

/-- Root positions are physical ordinals after declarations expand.
    Nested positions belong to their provider's ordered body. -/
structure Active where
  /-- Nested and forwarded calls inherit the root expansion's category. -/
  assembly : Bool := false
  root : Nat
  parents : List ((String × Nat) × Nat) := []
  privateRoots : PrivateRoots := .pure {}

def Active.address (a : Active) (line : Nat) := line :: a.root :: a.parents.map Prod.snd

end Vive.Surface.Frame.DeclarationFamily
