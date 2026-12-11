import Vive.Core.TypeBindings
import Vive.Source.Call
import Vive.Core.ValueInputs
import Vive.Core.Aliases
import Vive.Core.Check.Operands
import Vive.Core.Check.SlotType
import Vive.Core.Check.WindowSeparation
import Vive.Core.SourceScope

/-! Check call arguments and projected windows, then resolve the target procedure. -/
namespace Vive.Core

open Check

/-- Pair each actual slot with its formal type after substitution. -/
def callArguments (indices : List Nat) (formals : List Slot) (bindings : List (String × Ty)) :=
  List.zipWith (fun i (formal : Slot) => (i, formal.ty.subst bindings)) indices formals

def Check.multiplicities (indices : List Nat) : Std.HashMap Nat Nat :=
  indices.foldl (fun table i => table.alter i fun n => some (n.getD 0 + 1)) {}

@[inline] def checkCallArg (d : Caller) (indices : List Nat) (i : Nat) (formal : Ty) : Result Unit :=
  if formal.requiresUniqueActual && indices.count i > 1 then .error "duplicate slot in call"
  else checkCallType d i formal

/-- Shareable formals need no counts. Count a single exclusive actual directly.
    If several need unique slots, index the full call once and check the rest in order. -/
def checkCallArgs (d : Caller) (indices : List Nat) (args : List (Nat × Ty)) : Result Unit :=
  match args with
  | [] => pure ()
  | (i,formal) :: rest =>
    if formal.requiresUniqueActual && rest.any (·.2.requiresUniqueActual) then
      let counts := multiplicities indices
      args.forM fun (j,ty) =>
        if ty.requiresUniqueActual && counts.getD j 0 > 1 then .error "duplicate slot in call"
        else checkCallType d j ty
    else do
      checkCallArg d indices i formal
      checkCallArgs d indices rest

private def WindowActual.spelling (d : Caller) (a : WindowActual) : String :=
  let name := (d.slot a.slot).name
  let word : Arg → String := fun | .lit v => toString v | .reg i => (d.slot i).name
  match a.window with
  | none => name
  | some w => s!"{name}[{word w.start},{word w.count}]"

private def duplicateMessage (d : Caller) (args : List WindowActual) : String :=
  match WindowSeparation.firstConflict args with
  | some (earlier,later) =>
    if earlier.formal.isByteView && later.formal.isByteView then
      s!"duplicate slot in call: cannot prove {earlier.spelling d} and {later.spelling d} disjoint"
    else "duplicate slot in call"
  | none => "duplicate slot in call"

def checkWindowArgs (d : Caller) (args : List WindowActual) : Result Unit := do
  if (WindowSeparation.conflict args).isSome then throw (duplicateMessage d args)
  args.forM fun a => checkCallType d a.slot a.formal

/-- A returned window carries its own extent and retains the caller's backing.
    A position in that backing requires the original descriptor. -/
def Proc.positionUses (d : Proc) (root : String) : Bool :=
  d.args.any fun s =>
    !s.ty.isWindow && s.roots.contains root &&
      (s.live || d.liveOnExit true s || d.liveOnExit false s)

/-- A single projection needs one slot lookup. For sibling windows, visit
    each position holder once, looking up its roots among the projected names. -/
def Proc.projectsPosition (d : Proc) (ws : List CallWindow) : Bool :=
  match ws with
  | [] => false
  | [w] => d.args[w.position]?.any (fun root => d.positionUses root.name)
  | _ =>
    let holders := d.args.filter (fun s => s.origins.isSome && !s.ty.isWindow)
    if holders.isEmpty then false else
      let slots := d.args.toArray
      let names := Std.HashSet.ofList (ws.filterMap fun w => slots[w.position]?.map (·.name))
      holders.any fun s =>
        s.roots.any names.contains && (s.live || d.liveOnExit true s || d.liveOnExit false s)

def checkPositionWindows (d : Proc) (ws : List CallWindow) : Result Unit :=
  if d.projectsPosition ws then
    throw "a scoped position requires its original byte view across the call"
  else pure ()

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
  unless ty.isWindow || ty.sliceElement?.isSome do
    throw s!"'{base}' cannot supply a window"
  return (i, some { position, start := ← d.word start, count := ← d.word count })

def Check.inferredCallTypes (name : String) (params : List String) (bindings : List (String × Ty)) : Result (List Ty) :=
  params.mapM fun param => match bindings.lookup param with
    | some ty => pure ty
    | none => throw s!"spell the type arguments for '{name}' (no slot determines '{param}')"

/-- Collect the evidence from supplied inputs and result slots in formal
    order. A discarded output contributes no type. -/
def Check.argumentBindings (callee : Proc) (d : Caller) (actuals : List (Option (Nat × Option CallWindow))) :
    Result TypeBindings.Env :=
  (callee.args.zip actuals).foldlM (init := []) fun bs (formal, actual) =>
    match actual with
    | some (i,_) => inferCallBinding callee.sourceName bs formal.ty (d.slot i).ty
    | none => pure bs

/-- Infer omitted type arguments once from the known actuals. A vacant discarded
    result contributes no type evidence. Defer the operand list and reads
    when the header already determines the types. -/
@[macro_inline] def Check.callTypes (callee : Proc) (d : Caller) (spelled : List Ty)
    (actuals : List (Option (Nat × Option CallWindow))) (methods : MethodTable := []) : Result (List Ty) := do
  if callee.params.isEmpty || !spelled.isEmpty then return spelled
  let bindings ← argumentBindings callee d actuals
  if callee.interfaceMember.isSome then
    if let some receiver := bindings.lookup "Self" then
      if let some choices := methods.lookup callee.name then
        if let some (types,_) := choices.targets.find? (fun t => t.1.head? == some receiver) then
          -- resolveCall checks every actual against this unique associated tuple.
          return types
        if let .named n args := receiver then
          if let some family := choices.families.lookup n then
            return receiver :: family.types args
  inferredCallTypes callee.sourceName callee.params bindings

/-- Find the concrete declaration selected by a fixed binding or a
    float-family application. Other calls keep their lexical header. -/
def Check.specialization (methods : MethodTable) (d : Proc) (types : List Ty) : Result (Option String) := do
  if d.floatFamily then
    let [Ty.fp precision] := types | throw s!"'{d.name}' requires one concrete f32 or f64 argument"
    return some (d.floatInstanceName precision)
  if d.isMethod || !d.params.isEmpty then return methods.target? d.name types
  return none

def Check.callTarget (p : Program) (methods : MethodTable) (d : Proc) (types : List Ty) : Result (Proc × List Ty) := do
  let some name ← specialization methods d types | return (d,types)
  let target ← findProc p name
  unless target.params.isEmpty do throw s!"'{name}' expects {target.params.length} type arguments"
  return (target,[])

def Check.checkFrameArg (d : Caller) (requested target : Proc) (bindings : List (String × Ty)) (i : Nat) (window : Option CallWindow)
    (formal : Slot) : Result Unit := do
  if window.isSome && !formal.ty.isByteView then throw "byte window requires a byte formal"
  let slot := d.slot i
  if !formal.live && slot.ty.isWindow then
    unless slot.ty == formal.ty.subst bindings && window.isNone do
      throw "a view result needs its exact descriptor type"
  let actual := slot.brand
  let owned := fun (b : Option Vive.Core.IR.FieldIdentity) => b.all (·.owner == d.origin)
  unless actual == formal.brand || (d.origin == requested.origin && d.origin == target.origin &&
      owned actual && owned formal.brand) do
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

def Check.resolveCall (p : Program) (methods : MethodTable) (d : Caller) (requested : Proc) (types : List Ty)
    (actuals : List (Nat × Option CallWindow)) : Result Op := do
  unless requested.params.length == types.length do throw s!"'{requested.name}' expects {requested.params.length} type arguments"
  types.forM (validTy p d.params false)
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
      ⟨i, f.ty.subst bindings, w⟩) callee.args)
    checkPositionWindows callee windows
  return .call callee.name types indices windows

end Vive.Core
