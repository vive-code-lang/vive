-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex
import Vive.Core.DeferredIndex
import Vive.Core.IR.Declarations
import Vive.Core.IR.FieldLookup
import Vive.Core.IR.Operation
import Vive.SourceSlots.Names

namespace Vive.Core.FieldProjection

def field (records : List Record) (origin : LayoutSite) (ty : Ty) (name : String) : Result (Nat × Ty) := do
  let .named recordName args := ty | throw "ref.field requires a reference to a record"
  let some r := findDecl? records Record.name recordName | throw s!"unknown record '{recordName}'"
  unless r.cases.isEmpty do throw s!"match a case of variant '{recordName}' before projecting its payload"
  if r.isHostOwned then throw s!"opaque host type '{recordName}' has no projected fields"
  unless r.canReadFieldAt origin name do throw s!"record '{recordName}' is private to its module"
  let some found := r.fieldType? args name | throw s!"'{recordName}' has no field '{name}'"
  return found

def resolve (records : List Record) (origin : LayoutSite) (base : Ty) (fields : List String) : Result (PlacePath × Ty) := do
  let (indirect,ty) := match base with | .ref t => (true,t) | t => (false,t)
  let (indices,t) ← fields.foldlM (init := ([],ty)) fun (indices,t) f => do
    let (i,child) ← field records origin t f
    return (i :: indices,child)
  return (⟨indirect,indices⟩,t)

@[inline] def candidate (s : String) :=
  s.utf8ByteSize ≥ 3 && s.contains '.'

def path? (s : String) (privateRoot := true) : Option (String × List String) := do
  guard (candidate s)
  let ordinary := (Identifier.prefixEnd? s true).any fun i => s.get ⟨i⟩ == '.'
  guard (ordinary || s.front == '`' || s.front == '#')
  let root :: first :: rest := s.splitOn "." | none
  guard (ordinary || (SourceSlots.operandLabel? root).isSome || (privateRoot && Identifier.privateName root))
  guard ((first :: rest).all fun n => Identifier.valid n true)
  return (root, first :: rest)

/-- A continuation word must travel inside a dotted place or as a
    quoted selector. Private slot names have no authored dotted spelling. -/
def words (dst root : String) (fields : List String) (borrow := false) : List String :=
  let path := root :: fields
  (if borrow then "borrow.place" else "read.place") :: dst ::
    (if !path.contains "else" then path
     else if Identifier.privateName root then root :: fields.map SourceSlots.operandName
     else [String.intercalate "." path])

/-- A qualified input can share its first component with an output or a
    generated local. Use the longest declared prefix of a field path. -/
@[specialize] def receiver (known : String → Bool) (root : String) (fields : List String) :=
  seek root fields (root,fields)
where
  seek (name : String) (path : List String) (best : String × List String) : String × List String :=
    match path with
    | f :: rest@(_ :: _) =>
      let next := name ++ "." ++ f
      seek next rest (if known next then (next,rest) else best)
    | _ => best

/-- A partition may already have exposed several prefixes as frame slots. -/
@[specialize] def home (contains : String → Bool) (root : String) : List String → String × List String
  | [] => (root,[])
  | field :: rest =>
    let child := root ++ "." ++ field
    if contains child then home contains child rest else (root,field :: rest)

def actual (s callee : String) (pc : Nat) := s!"field '{s}' for '{callee}' (instruction {pc})"

def isActual (name : String) := "field '".isPrefixOf name

def acceptsReceiver (ty : Ty) := ty matches .named .. | .ref (.named ..)

/-- Inspect the original declarations before opening any projected slots. -/
def declaredSlot? (d : Proc) (name : String) :=
  let named := fun (s : Slot) => s.name == name
  d.args.find? named <|> d.locals.find? named

theorem declaredSlot?_eq (d : Proc) (name : String) :
    declaredSlot? d name = d.slots.find? (·.name == name) := by
  rw [declaredSlot?,Proc.slots,List.find?_append]
  cases d.args.find? (fun s => s.name == name) <;> rfl

private def slotType (ss : List Slot) (name : String) :=
  (ss.find? (·.name == name)).map (·.ty)

/-- Index the declared arguments and locals once. Parallel expansion can
    add private slots, so a changed declaration still uses its own lookup. -/
private def typeIndex (ss : List Slot) : {f // f = slotType} :=
  let idx := deferredIndex fun _ => Analysis.NameIndex.first (fun s : Slot => s.name) ss
  let lookup := fun current name =>
    let ty := (idx.get.get name).map (·.ty)
    if withPtrEq ss current (fun _ => slotType current name == ty) (by rintro rfl; exact beq_self_eq_true _) then
      ty
    else slotType current name
  ⟨lookup, by
    funext current name
    simp only [lookup,withPtrEq,beq_iff_eq]
    split <;> simp_all⟩

private def hasExtent (records : List Record) (site : LayoutSite) (ty? : String → Option Ty) (name : String) : Bool :=
  let token := name ++ ".extent"
  if (ty? token).isSome then true else
  let path := token.splitOn "."
  let (base,fields) := receiver (fun n => (ty? n).isSome) (path.headD name) path.tail
  (ty? base).any fun ty => acceptsReceiver ty && (resolve records site ty fields).isOk

/-- A grouped formal can occupy the entire dotted operand. Otherwise
    the suffix after the declared receiver selects fields of its value. -/
def extentReceiver (records : List Record) (p : Proc) :=
  hasExtent records p.layoutSite (fun n => (declaredSlot? p n).map (·.ty))

/-- Every prepared lookup agrees with direct resolution even in a later frame. -/
abbrev ExtentIndex := {f // f = extentReceiver}

def extentIndex (p : Proc) : ExtentIndex :=
  let args := typeIndex p.args
  let locals := typeIndex p.locals
  ⟨fun records d => hasExtent records d.layoutSite (fun n => args.val d.args n <|> locals.val d.locals n),
    by
      funext records d
      simp only [args.property,locals.property,slotType,extentReceiver,declaredSlot?,Option.map_orElse]⟩

/-- Parallel cuts can append private captures to the declaration. -/
def ExtentIndex.afterLine (idx : ExtentIndex) (locals : List Slot) (p : Proc) : ExtentIndex :=
  if withPtrEq locals p.locals (fun _ => locals.length == p.locals.length)
      (by intro h; rw [h,beq_self_eq_true]) then idx else extentIndex p

end Vive.Core.FieldProjection
