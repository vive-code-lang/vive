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

private def roleCell? (cells : RangeCells) (label : String) :=
  let key := Family.bindingName (Family.unbraced label)
  cells.find? (·.1 == key)

/-- Use the lexical cell for a whole name. A marked selection goes
    through the same private bindings as a written operand. -/
private def selectedRole (calls : Callables) (lex : RowBinding.Lexical) (cells : RangeCells) (t : Token) : Token := Id.run do
  unless t.role matches .composed _ do
    if let some (key,name,site) := roleCell? cells t.text then
      unless (t.part matches .argument ..) && lex.free t key do
        let some origin := site | return {t with text := name}
        let role := match origin.role with
          | .privateWord key formal => TokenRole.privateWord key formal
          | .spelling key => .spelling key
          | _ => .ordinary
        let place := (calls.workerToken {t.atCell origin.toSite with text := name,role}).placeKey
        return {place with role := origin.indices?.elim .ordinary TokenRole.indexed}
    unless t.text.contains '{' do return t
  let env := lex.columns (cellBindings cells) t
  if lex.literal env #[t] 0 t then return t
  let name := RowBinding.token env t lex
  let chosen := (RowBinding.locate lex.cells env t name lex).placeKey
  if chosen.text == t.text && chosen.toSite == t.toSite then return t
  if chosen.toSite != name.toSite && !(chosen.role matches .indexed _) then return {chosen with role := .ordinary}
  return chosen

def Callables.copyRole (calls : Callables) (label t : Token) : Token := Id.run do
  let .copiedRange steps := label.role | return t
  return steps.foldr (fun step (t : Token) =>
    match step with
    | .select cells headers =>
      selectedRole calls {rows := calls.bodySites,headers,cells := cellSites cells} cells t
    | .copy line stamp =>
      let scope : Family.Scope := {sites := calls.bodySites}
      Logical.Static.copyToken (scope.privateRoots line) line stamp t) t

/-- A range in a procedure sees its own static selections. -/
def Callables.rowRole (calls : Callables) (t : Token) : Token :=
  if (t.role matches .copiedRange _) && (calls.fragment? t.toSite).isNone
  then calls.copyRole t t else t

@[inline] private def selects (label : Token) (accepts : RangeCells → RowHeaders → Bool) :=
  match label.role with
  | .copiedRange steps => steps.any fun step => match step with
    | .select cells headers => accepts cells headers
    | .copy .. => false
  | _ => false

private def selectsRole (label : Token) (key : String) :=
  selects label fun cells _ => (roleCell? cells key).isSome

/-- Forward an input through a row that can select its written
    spelling. Explicit holes also work in a relay. -/
private def selectsInput (rows : Array RowOrigin) (owner : String × Nat) (label t : Token) :=
  selects label fun cells headers =>
    let env := cellBindings cells
    let key := RowBinding.cellKey (RowBinding.firstKey env t)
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
        let .select cells headers := step | none
        let has := fun key => cells.any (·.1 == key)
        RowBinding.workerColumn? headers has name slot.place ⟨slot.line,alias?⟩
    else none
  let place := key?.elim physical fun key =>
    (calls.workerToken (calls.copyRole label {physical with text := key})).placeKey
  ⟨place,none⟩

/-- An omitted operand uses the same worker binding as a written one. -/
def Callables.suppliedSlot? (calls : Callables) (t : Token) (input : StatementInput) : Option WorkerSlot := do
  let uses ← input.parameters.lookup 0
  let roles ← calls.workerFormals[t.operandName.unquoted.text]?
  Callables.workerRelay? roles uses

def Callables.inputRole? (calls : Callables) (inputs : StatementInputs) (label : Token) (operand := false) :
    Option ForwardedRole := do
  if let some slot := calls.workerBinding? (.statement inputs.definition) label.text then
    let alias := (DeclarationFamily.roleAlias? inputs.find? label.text).getD label.text
    let slot := if slot.place != label.text || alias == label.text then slot else
      ((calls.workerBinding? (.statement inputs.definition) alias).filter (·.line == slot.line)).getD slot
    return calls.workerPlace label label.text slot (some alias)
  let input? := inputs.find? (Family.bindingName label.text)
  let some input := input?
    | if selectsRole label label.text then return ⟨(calls.workerToken (calls.copyRole label label)).placeKey,none⟩ else none
  let t := input.operand label
  if let some slot := calls.suppliedSlot? t input then
    return calls.workerPlace label label.text slot (some t.operandName.unquoted.text)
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
def Callables.selectedRole? (calls : Callables) (cursor : Cursor) (label : Token) (operand := false) :
    Option ForwardedRole := do
  let some inputs := calls.fragment? label.toSite | return ⟨label,none⟩
  let t ← calls.inputRole? inputs label operand
  guard (calls.missingInput? cursor t.place true).isNone
  return t

def State.role? (s : State) (label : Token) :=
  (s.calls.selectedRole? s.cursor label).map (·.place)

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

/-- Resolve the lexical input before checking whether its place is live.
    The same choice serves calls, record construction and unpacking. -/
def Callables.declarationRole (calls : Callables) (role : ForwardedRole) : ForwardedRole := Id.run do
  let label := role.place
  let t := calls.rowRole label
  let direct := {role with place := t}
  let some (.declaration find?) := calls.rangeScope? label | return direct
  let some arg := find? (Family.bindingName t.text) | return direct
  if let some slot := (calls.workerScope? label.toSite).bind (calls.workerBinding? · t.text) then
    return calls.workerPlace label t.text slot none
  return ⟨calls.copyInput label (arg.operand t) arg,some arg⟩

private def storageName (t : Token) :=
  if !t.text.contains '`' then t
  else {t with text := String.join ((selectorParts t).map (·.unquoted.text))}

def recordPlace (c : Cursor) (t : Token) :=
  c.hasPlace t.text || (selectorParts t).head?.any (fun root => c.hasPlaceAt root.placeKey.unquoted)

/-- An unpack can introduce a fresh destination under the selected name. -/
def Callables.recordKey (calls : Callables) (role : Token) : Token :=
  storageName (calls.declarationRole ⟨role,none⟩).place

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
