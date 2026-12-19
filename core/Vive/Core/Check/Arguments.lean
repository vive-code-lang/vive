import Vive.Analysis.Indexed.Monadic
import Vive.Core.Instantiation.Selection
import Vive.Core.TypeBindings
import Vive.Source.Call
import Vive.Core.ValueInputs
import Vive.Core.Check.Operands
import Vive.Core.Check.Lookup
import Vive.Core.Check.WindowSeparation
import Vive.Core.IR.ObjectQueries
import Vive.Core.IR.PositionWindows
import Vive.Core.IR.SlotCounts
import Vive.Core.SourceScope

/-! Check call arguments and projected windows, then resolve the target procedure. -/
namespace Vive.Core

open Check

/-- Pair each actual slot with its formal type after substitution. -/
def callArguments (indices : List Nat) (formals : List Slot) (bindings : List (String × Ty)) :=
  List.zipWith (fun i (formal : Slot) => (i, formal.ty.subst bindings)) indices formals

@[inline] def Check.wholeArg (d : Caller) (repeated : Nat → Bool) (i : Nat) (formal : Ty) : Result Unit :=
  if formal.requiresUniqueActual && repeated i then .error "duplicate slot in call"
  else checkCallType d i formal

abbrev checkCallArg (d : Caller) (indices : List Nat) :=
  wholeArg d fun j => inline (repeatedSlots indices j)

/-- Count every actual. Switch to a shared table on the fourth exclusive
    formal if the remaining call is wide. Check in declaration order. -/
def checkCallArgs (d : Caller) (indices : List Nat) (args : List (Nat × Ty)) : Result Unit :=
  go 0 args
where
  go (seen : Nat) (xs : List (Nat × Ty)) : Result Unit :=
    match xs with
    | [] => pure ()
    | (i,t) :: rest =>
      let unique := t.requiresUniqueActual
      if unique && seen == 3 && xs.length > 24 then
        let counts := slotCounts indices indices.length
        xs.forM fun (j,u) => wholeArg d (fun k => counts.getD k 0 > 1) j u
      else do
        checkCallArg d indices i t
        go (if unique then seen + 1 else seen) rest

/-- Split off the final window before resolving its parent. An opening
    bracket inside quoted bytes belongs to the payload. -/
@[inline] def Check.Elaboration.splitActual (token : String) : String × String :=
  if token.back != ']' then (token,"") else
    let pos := (token.revFind (· == '[')).getD token.endPos
    (token.extract 0 pos, token.extract pos token.endPos)

private def WindowActual.spelling (d : Caller) (name : String) (a : WindowActual) : String :=
  let word : Arg → String := fun | .lit v => toString v | .reg i => d.label (d.slot i).name
  match a.window with
  | none => name
  | some w => s!"{name}[{word w.start},{word w.count}]"

private def duplicateMessage (d : Caller) (args : List WindowActual) (tokens : List String) : String :=
  match WindowSeparation.firstConflict args with
  | some (earlier,later) =>
    if earlier.formal.isWindow && later.formal.isWindow then
      let source := tokens[args.findIdx (·.slot == earlier.slot)]?
      let root := (source.map fun t => (Check.Elaboration.splitActual t).1).getD (d.slot earlier.slot).name
      let name := d.label root
      s!"duplicate slot in call: cannot prove {earlier.spelling d name} and {later.spelling d name} disjoint"
    else "duplicate slot in call"
  | none => "duplicate slot in call"

def checkWindowArgs (d : Caller) (args : List WindowActual) (tokens : List String := []) : Result Unit := do
  if (WindowSeparation.conflict args).isSome then throw (duplicateMessage d args tokens)
  args.forM fun a => checkCallType d a.slot a.formal

def checkPositionWindows (d : Proc) (ws : List CallWindow) : Result Unit :=
  if d.projectsPosition ws then
    throw "a scoped position requires its original byte view across the call"
  else pure ()

/-- Typed windows count objects. Raw and packed windows have already
    expressed both bounds in bytes. -/
def Check.projectionStride (records : List Record) : Ty → Result Nat
  | .view _ t => (ObjectShape.layoutOf records t).map (·.size)
  | _ => .ok 1

/-- A projected actual still occupies its original slot for call compatibility;
    its scalar bounds are read before any actual is transferred. -/
def Check.OperandScope.callActual (d : OperandScope) (token : String) (position : Nat) : Result (Nat × Option CallWindow) := do
  if !token.contains '[' then return (← d.index token, none)
  let malformed : Result (Nat × Option CallWindow) := throw s!"expected view[offset,count], got '{token}'"
  let [base, range] := token.splitOn "[" | malformed
  if !range.endsWith "]" then return ← malformed
  let [start, count] := (range.dropRight 1).splitOn "," | malformed
  let i ← d.index base
  let ty := (d.slot i).ty
  unless ty.isWindow || ty.sliceElement?.isSome || (ty matches .span | .owner | .ref .owner) do
    throw s!"'{base}' cannot supply a window"
  return (i, some { position, start := ← d.word start, count := ← d.word count })

def Check.inferredCallTypes (name : String) (params : List String) (bindings : List (String × Ty)) : Result (List Ty) :=
  params.mapM fun param => match bindings.lookup param with
    | some ty => pure ty
    | none => throw s!"spell the type arguments for '{name}' (no slot determines '{param}')"

/-- A fresh result can conflict with its receiver even when all inputs agree. -/
def Check.bindingIssue (formal slot : Slot) (bad : TypeBindings.Conflict) (reason : String) : String :=
  if formal.live || !mayLendScalar slot.ty then reason else
  let ty := formal.ty.subst [(bad.1,bad.2.1)]
  if mayLendScalar ty then typeMismatch slot ty else reason

/-- Start with the written type arguments and collect evidence from
    inputs and result slots in formal order. Discards contribute no type. -/
def Check.argumentBindings (callee : Proc) (d : Caller) (actuals : List (Option (Nat × Option CallWindow)))
    (seed : TypeBindings.Env := []) : Result TypeBindings.Env :=
  Analysis.Indexed.foldPairsM callee.args actuals seed fun bs _ formal actual =>
    match actual with
    | some (i,_) =>
      let slot := d.slot i
      (TypeBindings.collect bs formal.ty slot.ty).mapError fun bad =>
        bindingIssue formal slot bad (parameterIssue callee.sourceName bad)
    | none => pure bs

/-- Infer omitted type arguments once from the known actuals. A vacant discarded
    result contributes no type evidence. Defer the operand list and reads
    when the header already determines the types. -/
@[macro_inline] def Check.callTypes (callee : Proc) (d : Caller) (spelled : List Ty)
    (actuals : List (Option (Nat × Option CallWindow))) (methods : MethodLookup := MethodTable.direct []) : Result (List Ty) := do
  if (callee.params.drop spelled.length).isEmpty then return spelled
  let bindings ← argumentBindings callee d actuals (callee.params.zip spelled)
  if callee.interfaceMember.isSome then
    if let some receiver := bindings.lookup "Self" then
      if let some choices := methods.lookup callee.name then
        if let some (types,_) := choices.targets.find? (fun t => t.1.head? == some receiver) then
          -- Keep the explicit prefix. resolveCall checks the complete tuple.
          return spelled ++ types.drop spelled.length
        if let .named n args := receiver then
          if let some family := choices.families.lookup n then
            return spelled ++ (receiver :: family.types args).drop spelled.length
  inferredCallTypes callee.sourceName callee.params bindings

/-- A fixed binding selects a body. Other calls keep their lexical header. -/
def Check.specialization (methods : MethodLookup) (d : Proc) (types : List Ty) : Result (Option String) := do
  if d.isMethod || !d.params.isEmpty then return methods.target? d.name types
  return none

def Check.callTarget (p : Program) (methods : MethodLookup) (d : Proc) (types : List Ty) : Result (Proc × List Ty) := do
  let some name ← specialization methods d types | return (d,types)
  let target ← findProc p name
  unless target.params.isEmpty do throw s!"'{name}' expects {target.params.length} type arguments"
  return (target,[])

def Check.checkFrameArg (d : Caller) (requested target : Proc) (bindings : List (String × Ty)) (i : Nat) (window : Option CallWindow)
    (formal : Slot) : Result Unit := do
  if window.isSome && !formal.ty.isWindow then throw "a projected argument requires a view formal"
  let slot := d.slot i
  if !formal.live && slot.ty.isWindow then
    unless slot.ty == formal.ty.subst bindings && window.isNone do
      throw "a view result needs its exact descriptor type"
  let actual := slot.brand
  let owned := fun (b : Option Vive.Core.IR.FieldIdentity) => b.all (·.owner == d.origin)
  unless actual == formal.brand || owned actual && (formal.brand.isNone ||
      d.origin == requested.origin && d.origin == target.origin && owned formal.brand) do
    throw s!"frame mismatch calling '{requested.name}' at '{formal.name}'"

/-- Visit the issued slots in declaration order. Both lists must end
    together for every argument to have a checked formal position. -/
def Check.checkFrameArgs (d : Caller) (requested target : Proc) (bindings : List (String × Ty))
    (actuals : List (Nat × Option CallWindow)) (formals : List Slot) : Result Unit :=
  match actuals,formals with
  | [], [] => pure ()
  | (i,w) :: more, f :: fs => do
    checkFrameArg d requested target bindings i w f
    checkFrameArgs d requested target bindings more fs
  | _, _ => throw s!"'{target.name}' expects {target.args.length} arguments"

def Check.resolveCall (p : Program) (methods : MethodLookup) (d : Caller) (requested : Proc) (types : List Ty)
    (actuals : List (Nat × Option CallWindow)) (tokens : List String := []) : Result Op := do
  unless requested.params.length == types.length do throw s!"'{requested.name}' expects {requested.params.length} type arguments"
  types.forM (validType (findDecl? p.records Record.name) d.params false)
  Requirements.checkArguments p.records requested (requested.params.zip types)
  let (callee,types) ← callTarget p methods requested types
  let bindings := callee.params.zip types
  checkFrameArgs d requested callee bindings actuals callee.args
  let indices := actuals.map Prod.fst
  let windows := actuals.filterMap Prod.snd
  if windows.isEmpty then
    checkCallArgs d indices (callArguments indices callee.args bindings)
  else
    checkWindowArgs d (actuals.zipWith (fun (i, w) (f : Slot) =>
      ⟨i, f.ty.subst bindings, w⟩) callee.args) tokens
    checkPositionWindows callee windows
  return .call callee.name types indices windows

end Vive.Core
