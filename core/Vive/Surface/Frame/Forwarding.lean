-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Arguments
import Vive.Surface.Frame.State
import Vive.Surface.Frame.Range
import Vive.Surface.Frame.Logical

/-! Align written operands and forwarded names with a declaration.
    The editor and both call readers use the same position and override rules. -/
namespace Vive.Surface.Frame

private def invalidRange := "expected one forwarded argument range within the declared places"

/-- Align the explicit prefix and suffix with the declaration. Only the
    fields between them need a synthesized operand. -/
def expandRangeM (site : Token) (args : List α) (fields : List β)
    (isRange : α → Bool) (middle : α → List β → Compile (List α)) : Compile (List α) := do
  match alignArguments args fields isRange with
  | .direct => return args
  | .invalid => problem site invalidRange
  | .gap before gap omitted after_ => return before ++ (← middle gap omitted) ++ after_

def expandRange (site : Token) (args : List α) (fields : List β)
    (isRange : α → Bool) (operand : α → β → α) : Compile (List α) :=
  expandRangeM site args fields isRange fun gap omitted => pure (omitted.map (operand gap))

/-- Copy the matching formal slice when the operands already name places. -/
def forwardPlaces (args fields : List α) (spelling : α → String) : Except String (List α) :=
  match alignArguments args fields (fun arg => spelling arg == "..") with
  | .direct => .ok args
  | .invalid => .error invalidRange
  | .gap before _ omitted after_ => .ok (before ++ omitted ++ after_)

def cellBindings (cells : RangeCells) : Substitution.Bindings :=
  Std.HashMap.ofList (cells.map fun (key,value,_) => (key,value))

def cellSites (cells : RangeCells) : RowSites := some fun key => (cells.lookup key).bind Prod.snd

/-- Prefer an exact binding to a protected column with the same
    public label, independently of the order of the map entries. -/
private def roleCell? (cells : RangeCells) (label : String) :=
  let find := fun key => cells.find? (·.1 == key)
  find label <|> find ("`" ++ label ++ "`")

/-- Give the receiver of a hidden field the same selection as a
    written receiver. Interpolations already carry their own marks. -/
private def roleSource (t : Token) : Token := Id.run do
  let t := if t.role matches .forwarded then {t with role := .ordinary} else t
  unless t.text.contains '.' do return t
  let marks := match t.role with | .composed ms => ms | _ => []
  let root := t.text.takeWhile (· != '.')
  if marks.head?.any (·.1 == 0) || (root.contains '{' && !Family.bracedName root) then return t
  return {t with role := .composed ((0,{width := root.length}) :: marks)}

/-- A whole cell names its place directly. For a supplied operand,
    replay the columns visible to each of its components. -/
private def selectedRole (lex : RowBinding.Lexical) (cells : RangeCells) (t : Token) : Token := Id.run do
  let supplied := t.part matches .argument ..
  if !supplied || lex.supplied.isEmpty then
    let hole := (Family.wholeHole? t).bind (roleCell? cells)
    if let some (key,name,site) := hole <|> roleCell? cells t.text then
      unless supplied && lex.free t key do
        let some origin := site | return {t with text := name}
        return {t.atCell origin.toSite with
          text := origin.place name, role := origin.indices?.elim .ordinary TokenRole.indexed}
    unless t.text.contains '{' || t.role matches .composed _ do return t
  let env := cellBindings cells
  let source := if supplied then lex.selectedInput env (roleSource t) else t
  let env := lex.columns env source
  if lex.literal env #[source] 0 source then return t
  let source := if source.role matches .ordinary then t else source
  let name := RowBinding.token env source lex
  let chosen := (RowBinding.locate lex.cells env source name lex).placeKey
  if chosen.text == t.text && chosen.toSite == t.toSite then return t
  if chosen.toSite != name.toSite && !(chosen.role matches .indexed _) then return {chosen with role := .ordinary}
  return chosen

def Callables.copyRole (calls : Callables) (label t : Token) : Token := Id.run do
  let .copiedRange steps := label.role | return t
  return steps.foldr (fun step (t : Token) =>
    match step with
    | .select cells headers supplied =>
      selectedRole {rows := calls.bodySites,headers,supplied,cells := cellSites cells} cells t
    | .copy line stamp =>
      let scope : Family.Scope := {sites := calls.bodySites}
      Logical.Static.copyToken (scope.privateRoots line) line stamp t) t

/-- A bare range in a procedure sees its own static selections.
    A range supplied as syntax keeps the scope of its caller. -/
def Callables.rowRole (calls : Callables) (t : Token) : Token :=
  if (t.role matches .copiedRange _) && (calls.fragment? t.toSite).isNone
  then calls.copyRole t t else t

@[inline] private def selects (label : Token) (accepts : RangeCells → RowHeaders → Bool) :=
  match label.role with
  | .copiedRange steps => steps.any fun step => match step with
    | .select cells headers _ => accepts cells headers
    | .copy .. => false
  | _ => false

private def selectsRole (label : Token) (key : String) :=
  selects label fun cells _ => (roleCell? cells key).isSome

/-- Forward an input through a row that can select its written
    spelling. Explicit holes also work in a relay. -/
private def selectsInput (rows : Array RowOrigin) (owner : String × Nat) (label t : Token) :=
  selects label fun cells headers =>
    let env := cellBindings cells
    let key := RowBinding.cellKey env (RowBinding.firstKey env t)
    env.contains key && (Family.bracedName t.text || RowBinding.visible rows headers owner key)

structure ForwardedRole where
  place : Token
  source? : Option StatementInput

def SuppliedInput.operand (arg : StatementInput) (site : Token) :=
  (Logical.markedInput {site with text := arg.text,role := .forwarded} arg.marks arg.holes).placeKey

/-- Preserve explicitly protected names through static selections, then
    look up a whole quoted place or group by its unquoted name. -/
def Callables.copyInput (calls : Callables) (label t : Token) (arg : StatementInput) : Token := Id.run do
  let part := match arg.assembly? 0 with
    | some owner => .assembled owner.1 owner.2 t.ordinal
    | none => arg.part t.part 0
  let t := if label.role matches .copiedRange _ then
      let place := {t with part := .argument t.part arg.key 0}
      let out := calls.copyRole label place
      if out.toSite == place.toSite then {out with part} else out
    else {t with part}
  unless arg.marks.isEmpty do return t
  -- A pending public hole still denotes the caller's supplied place.
  let t := if t.role matches .composed _ then {t with role := .forwarded} else t
  if t.text.front == '`' then
    let key := Source.memberName t.text
    if !key.contains '`' then return {t with text := key}
  return t

/-- A written role, a selected contract and a relay all use the
    innermost place visible to the worker. -/
def Callables.workerPlace (calls : Callables) (label : Token) (name : String)
    (slot : WorkerSlot) (alias? : Option String) : ForwardedRole :=
  let physical := {label with text := slot.place, role := .forwarded}
  let key? := if let .copiedRange steps := label.role then
      steps.findSome? fun (step : RangeStep) => do
        let .select cells headers _ := step | none
        let has := fun key => cells.any (·.1 == key)
        RowBinding.workerColumn? headers has name slot.place ⟨slot.line,alias?⟩
    else none
  let place := key?.elim physical fun key =>
    (calls.workerToken (calls.copyRole label {physical with text := key})).placeKey
  ⟨place,none⟩

def Callables.inputRole? (calls : Callables) (inputs : StatementInputs) (label : Token) (operand := false) :
    Option ForwardedRole := do
  if let some slot := calls.workerBinding? (.statement inputs.definition) label.text then
    let alias := (DeclarationFamily.roleAlias? inputs.find? label.text).getD label.text
    let slot := if slot.place != label.text || alias == label.text then slot else
      ((calls.workerBinding? (.statement inputs.definition) alias).filter (·.line == slot.line)).getD slot
    return calls.workerPlace label label.text slot (some alias)
  let input? := DeclarationFamily.supplied? inputs.find? (DeclarationFamily.placeKey label.text)
  let some input := input?
    | if selectsRole label label.text then return ⟨(calls.workerToken (calls.copyRole label label)).placeKey,none⟩ else none
  let t := input.operand label
  for r in input.workers do
    let owner := r.statement?.elim (WorkerOwner.declaration r.file? r.instance?) WorkerOwner.statement
    let name := Source.memberName r.key
    if let some slot := calls.workerBinding? owner name then
      return calls.workerPlace label name slot r.alias?
  if let some owner := input.supplier? then
    let name := t.operandName.unquoted.text
    if let some slot := calls.workerBinding? (.statement owner) name then
      return calls.workerPlace label name slot (some t.text)
    guard (!input.marks.isEmpty || selectsInput calls.bodySites owner label t)
  -- The operand reader replays each token of a supplied path.
  let label := if operand && Family.pathCell input.text then {label with role := .ordinary} else label
  return ⟨calls.copyInput label t input,some input⟩

/-- A fragment forwards its own inputs and locals, in the same way
    as a nested template. A bare role never sees a caller by accident. -/
def State.selectedRole? (s : State) (label : Token) (operand := false) : Option ForwardedRole := do
  let some inputs := s.calls.fragment? label.toSite | return ⟨label,none⟩
  let t ← s.calls.inputRole? inputs label operand
  guard (s.missingInput? t.place true).isNone
  return t

def State.role? (s : State) (label : Token) :=
  (s.selectedRole? label).map (·.place)

/-- A result can acquire a fresh name. Required inputs need a visible place. -/
def State.forwardRole (s : State) (site : Token) (key : String) (live : Bool) (place : Token → α) : Compile α := do
  if key == anonymousResult then problem site "supply the anonymous result positionally"
  let some t := s.role? {site with text:=key} | problem site (missingPlace key)
  if live && !s.cursor.hasPlace t.text then problem site (missingPlace key)
  return place t

/-- A hidden operand can belong to an enclosing declaration. -/
def Callables.rangeScope? (calls : Callables) (gap : Token) : Option RoleScope := do
  let row ← calls.bodySites[gap.sourceLine-1]?
  (← argumentOwner? (← row.rangeOwner? "" gap.sourceColumn) gap.part).roles?

def Callables.declarationRole? (calls : Callables) (label t : Token) : Option ForwardedRole := do
  let some (.declaration find?) := calls.rangeScope? label | none
  let arg ← DeclarationFamily.supplied? find? (DeclarationFamily.placeKey t.text)
  return ⟨calls.copyInput label (arg.operand t) arg,some arg⟩

private def storageName (t : Token) :=
  if !t.text.contains '`' then t
  else {t with text := String.join ((selectorParts t).map (·.unquoted.text))}

def recordPlace (c : Cursor) (t : Token) :=
  c.hasPlace t.text || (selectorParts t).head?.any (fun root => c.hasPlaceAt root.placeKey.unquoted)

/-- Pack and unpack select the same existing place. An unpack with
    no visible target can still introduce the field under its own name. -/
def Callables.recordKey (calls : Callables) (c : Cursor) (role : Token) : Token := Id.run do
  let t := calls.rowRole role
  let direct := storageName t
  if recordPlace c direct then return direct
  let some arg := calls.declarationRole? role t | return direct
  let bound := storageName arg.place
  return if recordPlace c bound then bound else direct

/-- Only labels immediately following the range can override its positions. -/
def namedRange (site : Token) (args : List α) (fields : List β)
    (isRange : α → Bool) (named : α → Option (Token × α))
    (fill : α → List β → List (Token × α) → Compile (List α)) : Compile (List α) := do
  let mut positional := #[]
  let mut labels := #[]
  let mut afterRange := false
  for arg in args do
    if let some pair := named arg then
      unless afterRange do problem pair.1 "a named operand must immediately follow an argument range"
      labels := labels.push pair
    else
      afterRange := isRange arg
      positional := positional.push arg
  expandRangeM site positional.toList fields isRange fun gap omitted => fill gap omitted labels.toList

def placeOverrides (omitted : List β) (overrides : List (Token × α))
    (key : β → String) (supply : β → String → Compile α) : Compile (List α) := do
  let extra := fun (label : Token) =>
    if omitted.any (fun field => key field == label.text) then
      problem label s!"'{label.text}': supply unique names in declaration order"
    else problem label s!"'{label.text}' is outside the forwarded range"
  return (← selectOverrides key supply extra omitted overrides #[]).toList

end Vive.Surface.Frame
