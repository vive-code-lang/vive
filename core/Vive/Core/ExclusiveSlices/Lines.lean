import Vive.Core.ExclusiveSlices.Children
import Vive.Core.SourceScope
import Vive.Core.ValueInputs
import Vive.Source.Call
import Vive.Core.Requirements.Structural
import Vive.Core.TypeSyntax
import Vive.Core.FieldProjection

/-! Lower an exclusive-slice instruction using its child views and generated worker names. -/
namespace Vive.Core.ExclusiveSlices

structure Child where
  name : String
  first : String
  count : String
  elem : Ty

structure Names where
  root : String
  first : String
  count : String
  cut : String
  size : String
  right : String
  refusal : String
  exchange : String
  swap : String

private def calleeName (target name : String) : String :=
  name ++ target.dropWhile (· != '<')

inductive EditOwner where
  | child | buffer | cell | slots | view | array (count : Nat) | ownedArray (count : Nat)
  deriving BEq, Hashable

abbrev ChildTargets := Std.HashMap String String
abbrev EditTargets := Std.HashMap (String × EditOwner) String

def editOwner (records : List Record) (d : Proc) (owner : String) : EditOwner :=
  let slot := FieldProjection.declaredSlot? d
  let ty := (slot owner).map (·.ty) <|> do
    let (root,path) ← FieldProjection.path? owner
    let (root,path) := FieldProjection.receiver (fun n => (slot n).isSome) root path
    (FieldProjection.resolve records d.layoutSite (← slot root).ty path).toOption.map Prod.snd
  match ty with
  | some (Ty.array count elem) =>
    let numeric := fun n => d.bounds.contains (.integer,n) || d.bounds.contains (.floating,n)
    let permits := fun use => (elem.useParams records use).any (·.all numeric)
    if permits .duplicate && permits .forget then .array count else .ownedArray count
  | some (Ty.buf _) => .buffer
  | some (Ty.cell _) => .cell
  | some (Ty.slots _) => .slots
  | some (Ty.view true _) => .view
  | _ => .child

/-- A leading child becomes part of one backing owner and a pair of
    bounds. None of those arguments denotes the child itself. Each
    ordinary formal moves past the owner and the extra bound per child. -/
def physicalPermit? (count : Nat) (p : Effects.Permit) : Result (Option Effects.Permit) := do
  if p.slot < count then
    unless p.fields.isEmpty do throw s!"invalid resource path '{p.spelling}'"
    return none
  return some {p with slot := p.slot + count + 1}

/-- A child or resident disappears into owner and index arguments. Check
    the authored place while both the caller and the formal are visible. -/
private def checkAdaptation (caller callee : Proc) (parent : String) (formal : Slot) : Result Unit := do
  let slot := FieldProjection.declaredSlot? caller
  let actual := (slot parent <|> do
    let (root,fields) ← FieldProjection.path? parent
    slot (FieldProjection.receiver (fun n => (slot n).isSome) root fields).1).bind (·.brand)
  unless IR.FieldIdentity.compatible caller.origin actual formal.brand do
    throw (IR.FrameOrigin.incompatible callee.name formal.name callee.location)

/-- Expand a call between child workers after binding its lexical
    operands. The continuation and grants belong to the same call. -/
def forward (get : String → Result Child) (root target : String) (caller callee : Proc)
    (line : Line) : Result Line := do
  let some inv ← line.content.call? | throw "expected a call to an exclusive child worker"
  let cs := children callee
  let args ← inv.binding.bind inv.target (ValueInputs.bindings caller) callee.args.length
  let lowered ← match cs, args with
    | [formal], actual :: tail => do
      let c ← get actual
      checkAdaptation caller callee actual formal
      pure (root :: c.first :: c.count :: tail)
    | [first,second], left :: right :: tail => do
      let a ← get left
      let b ← get right
      if a.name == b.name then throw s!"cannot lend the same exclusive child '{left}' twice"
      checkAdaptation caller callee left first
      checkAdaptation caller callee right second
      pure (root :: a.first :: a.count :: b.first :: b.count :: tail)
    | _, _ => throw s!"exclusive children of '{inv.target}' must come from one split or a live child parameter"
  let effectLimit ← line.effectLimit.mapM fun ps => ps.filterMapM (physicalPermit? cs.length)
  let binding := {inv.binding with operands := some lowered}
  return {line with issuers := #[], content := .invoke {inv with target, binding}, effectLimit}

/-- Each grant can lend from the backing owner or a live child. -/
inductive PairKind where
  | split | ranges | window
  deriving BEq, Hashable

inductive PairForm where
  | owner (kind : PairKind) | child (kind : PairKind)
  deriving BEq, Hashable

def PairForm.suffix : PairForm → String
  | .owner .split => "_split"
  | .child .split => "_split_child"
  | .owner .ranges => "_ranges"
  | .child .ranges => "_ranges_child"
  | .owner .window => "_window"
  | .child .window => "_window_child"

/-- Match the opcode and then its operands. Proofs of the rewrite can
    split on the command without enumerating every operand layout. -/
def lowerLine (records : List Record) (scope : ProcedureScope) (ids : ChildTargets) (edits : EditTargets) (n : Names)
    (d : Proc) (spans : List Child) (line : Line) : Result Line := do
  let command :: args := line.words | return line
  match command with
  | "call" => lowerCall none args
  | "split.call" => lowerCall (some .split) args
  | "ranges.call" => lowerCall (some .ranges) args
  | "window.call" => lowerCall (some .window) args
  | "buffer.repeat" =>
    let dst :: count :: seed :: tail := args | return line
    return {line with content := supplied (n.root ++ "_repeat") (dst :: count :: seed :: tail)}
  | "edit.call" =>
    let target :: parent :: index :: tail := args | return line
    let kind := editOwner records d parent
    let (name,_) ← nameArg target
    let callee ← scope.resolveAt d.layoutSite line.issuedIn name
    let some worker := edits[(callee.name,kind)]? | throw "missing resident edit procedure"
    if let item :: _ := callee.args then checkAdaptation d callee parent item
    let args ← if kind == .child then do
        let c ← get parent
        pure (n.root :: c.first :: c.count :: index :: tail)
      else pure (parent :: index :: tail)
    return {line with issuers := #[], content := supplied (calleeName target worker) args}
  | "slice.view" =>
    let dst :: name :: edge := args | return line
    let c ← get name
    return {line with content := ["slice.open",dst,n.root,c.first,c.count] ++ edge}
  | "slice.exchange" => indexed n.exchange args
  | "slice.swap" => indexed n.swap args
  | "slice.reverse" =>
    let name :: edge := args | return line
    let c ← get name
    return {line with content := ["buffer.reverse_range",n.root,c.first,c.count] ++ edge}
  | "slice.len" =>
    let dst :: name :: edge := args | return line
    measured dst name edge
  | "read.place" =>
    let dst :: name :: "len" :: edge := args | return line
    measured dst name edge
  | _ => return line
where
  supplied (target : String) (args : List String) := "call" :: target :: args
  get (name : String) : Result Child := (spans.find? (·.name == name)).elim
    (throw s!"expected an exclusive slice parameter, found '{name}'") pure
  indexed (worker : String) (args : List String) : Result Line := do
    let name :: i :: value :: edge := args | return line
    let c ← get name
    let target := worker ++ "<" ++ c.elem.spelling ++ ">"
    return {line with content := supplied target (n.root :: c.first :: c.count :: i :: value :: edge), resolvedCall := some [c.elem]}
  measured (dst name : String) (edge : List String) : Result Line := do
    if let some c := spans.find? (·.name == name) then
      return {line with content := ["set",dst,c.count] ++ edge}
    return line
  lowerCall (pair : Option PairKind) (args : List String) : Result Line := do
    let target :: args := args | return line
    let (name,_) ← nameArg target
    let callee ← scope.resolveAt d.layoutSite line.issuedIn name
    let some internal := ids[callee.name]? | do
      if pair.isSome then throw s!"'{name}' must take two exclusive children"
      return line
    -- The authored target is resolved. The fresh worker can be a package alias.
    let some kind := pair | forward get n.root (calleeName target internal) d callee line
    let line := {line with issuers := #[]}
    let cs := children callee
    match kind, cs, args with
    | .window, [_], parent :: rest@(_ :: _ :: _)
    | .split, [_,_], parent :: rest@(_ :: _)
    | .ranges, [_,_], parent :: rest@(_ :: _ :: _ :: _ :: _) =>
      cs.forM (checkAdaptation d callee parent)
      let (form,inputs) := match spans.find? (·.name == parent) with
        | none => (PairForm.owner kind, parent :: rest)
        | some c => (PairForm.child kind, n.root :: c.first :: c.count :: rest)
      return {line with content := supplied (calleeName target (internal ++ form.suffix)) inputs}
    | _, _, _ => throw s!"exclusive children of '{name}' must come from one split or a live child parameter"

end Vive.Core.ExclusiveSlices
