import Vive.Core.SourceScope
import Vive.Core.ValueInputs
import Vive.Source.Call
import Vive.Core.Requirements.Structural
import Vive.Core.Aliases
import Vive.Core.FieldProjection

/-! Lower an exclusive-slice instruction using its child views and generated worker names. -/
namespace Vive.Core.ExclusiveSlices

def element? : Ty → Option Ty
  | .named "mutslice" [t] => some t
  | _ => none

def children (d : Proc) := d.args.takeWhile fun s => (element? s.ty).isSome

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
  match target.splitOn "<" with
  | _ :: args@(_ :: _) => name ++ "<" ++ String.intercalate "<" args
  | _ => name

inductive EditOwner where
  | child | buffer | cell | slots | view | array (count : Nat) | ownedArray (count : Nat)
  deriving BEq, Hashable

abbrev ChildTargets := Std.HashMap String String
abbrev EditTargets := Std.HashMap (String × EditOwner) String

def editOwner (records : List Record) (d : Proc) (owner : String) : EditOwner :=
  let slot := fun name => (d.slots.find? (·.name == name)).map (·.ty)
  let ty := slot owner <|> do
    let (root,path) ← FieldProjection.path? owner
    let (_,field) ← (FieldProjection.resolve records d.layoutSite (← slot root) path).toOption
    pure field
  match ty with
  | some (Ty.array count elem) =>
    if elem.useParams records .duplicate == some [] && elem.useParams records .forget == some []
      then .array count else .ownedArray count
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

/-- Expand a call between child workers after binding its lexical
    operands. The continuation and grants belong to the same call. -/
def forward (get : String → Result Child) (root target : String) (caller callee : Proc)
    (line : Line) : Result Line := do
  let some inv ← line.content.call? | throw "expected a call to an exclusive child worker"
  let cs := children callee
  let args ← inv.binding.bind inv.target (ValueInputs.bindings caller) callee.args.length
  let lowered ← match cs, args with
    | [_], actual :: tail => do
      let c ← get actual
      pure (root :: c.first :: c.count :: tail)
    | [_,_], left :: right :: tail => do
      let a ← get left
      let b ← get right
      if a.name == b.name then throw s!"cannot lend the same exclusive child '{left}' twice"
      pure (root :: a.first :: a.count :: b.first :: b.count :: tail)
    | _, _ => throw s!"exclusive children of '{inv.target}' must come from one split or a live child parameter"
  let effectLimit ← line.effectLimit.mapM fun ps => ps.filterMapM (physicalPermit? cs.length)
  let binding := {inv.binding with operands := some lowered}
  return {line with content := .invoke {inv with target, binding}, effectLimit}

def lowerLine (records : List Record) (scope : ProcedureScope) (ids : ChildTargets) (edits : EditTargets) (n : Names)
    (d : Proc) (spans : List Child) (line : Line) : Result Line := do
  match line.words with
  | "buffer.repeat" :: dst :: count :: seed :: tail =>
    return {line with content := ["call",n.root ++ "_repeat",dst,count,seed] ++ tail}
  | "edit.call" :: target :: parent :: index :: tail =>
    let kind := editOwner records d parent
    let (name,_) ← nameArg target
    let callee ← scope.resolveCall d.layoutSite name
    let some worker := edits[(callee.name,kind)]? | throw "missing resident edit procedure"
    if kind != .child then
      return {line with content := ["call",calleeName target worker,parent,index] ++ tail}
    let c ← get parent
    return {line with content := ["call",calleeName target worker,n.root,c.first,c.count,index] ++ tail}
  | "slice.view" :: dst :: name :: edge =>
    let c ← get name
    return {line with content := ["slice.open",dst,n.root,c.first,c.count] ++ edge}
  | "slice.exchange" :: name :: i :: item :: edge =>
    let c ← get name
    return {line with content := ["call",n.exchange++"<"++c.elem.spelling++">",n.root,c.first,c.count,i,item] ++ edge,
                       resolvedCall := some [c.elem]}
  | "slice.swap" :: name :: i :: j :: edge =>
    let c ← get name
    return {line with content := ["call",n.swap++"<"++c.elem.spelling++">",n.root,c.first,c.count,i,j] ++ edge,
                       resolvedCall := some [c.elem]}
  | "slice.reverse" :: name :: edge =>
    let c ← get name
    return {line with content := ["buffer.reverse_range",n.root,c.first,c.count] ++ edge}
  | "slice.len" :: dst :: name :: edge | "read.place" :: dst :: name :: "len" :: edge =>
    if let some c := spans.find? (·.name == name) then
      return {line with content := ["set",dst,c.count] ++ edge}
    return line
  | words => lowerCall words
where
  get (name : String) : Result Child := (spans.find? (·.name == name)).elim
    (throw s!"expected an exclusive slice parameter, found '{name}'") pure
  lowerCall (words : List String) : Result Line := do
    let command :: target :: args := words | return line
    if command != "call" && command != "split.call" && command != "ranges.call" then return line
    let (name,_) ← nameArg target
    let callee ← scope.resolveCall d.layoutSite name
    let some internal := ids[callee.name]? | do
      if command != "call" then throw s!"'{name}' must take two exclusive children"
      return line
    match command, children callee, args with
    | "call", _, _ => forward get n.root (calleeName target internal) d callee line
    | "split.call", [_,_], root :: cut :: tail =>
      if let some c := spans.find? (·.name == root) then
        return {line with content := ["call",calleeName target (internal++"_split_child"),
          n.root,c.first,c.count,cut] ++ tail}
      return {line with content := ["call",calleeName target (internal++"_split"),root,cut] ++ tail}
    | "ranges.call", [_,_], root :: a :: b :: c :: e :: tail =>
      let bounds := [a,b,c,e]
      if let some parent := spans.find? (·.name == root) then
        return {line with content := ["call",calleeName target (internal++"_ranges_child"),
          n.root,parent.first,parent.count] ++ bounds ++ tail}
      return {line with content := ["call",calleeName target (internal++"_ranges"),root] ++ bounds ++ tail}
    | _, _, _ => throw s!"exclusive children of '{name}' must come from one split or a live child parameter"

end Vive.Core.ExclusiveSlices
