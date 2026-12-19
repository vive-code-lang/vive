-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceOperands.Plan
import Vive.Core.Result.Location
import Vive.Core.Check.Continuation
import Vive.Core.DeferredIndex
import Vive.Core.Requirements.Structural
import Vive.Core.SourceScope
import Vive.Core.FieldProjection
import Vive.Core.IR.Operands
import Vive.Core.Check.Operands
import Vive.Core.Check.Resolve.References
import Vive.Core.TypeBindings

/-! Resolve projected operands to existing fields, reads or loans.
    The resulting partition plan is applied after instruction resolution. -/
namespace Vive.Core.Check

/-- Projected paths are bound in the declaration, before private inputs
    are renamed or new field slots are allocated. -/
abbrev DeclaredSlots (d : Proc) :=
  { read : String → Option Slot // read = FieldProjection.declaredSlot? d }

namespace DeclaredSlots

abbrev direct (d : Proc) : DeclaredSlots d := ⟨_,rfl⟩

def ofScope (scope : OperandScope) (same : scope = .ofProc d) : DeclaredSlots d :=
  ⟨scope.find?, by subst scope; funext n; rw [OperandScope.find?_eq,FieldProjection.declaredSlot?_eq]⟩

def delayed (d : Proc) : DeclaredSlots d :=
  let memo := deferredIndex fun _ => ofScope (.ofProc d) rfl
  ⟨fun name => memo.get.val name, memo.get.property⟩

theorem eq_direct (names : DeclaredSlots d) : names = direct d := Subtype.ext names.property

end DeclaredSlots

namespace PlaceOperands

theorem fieldAfter {slots : Array Slot} (named : slots[root]!.ty = .named n args) :
    ∀ i ∈ List.range' slots.size count, root < i := by
  have bound : root < slots.size := by
    by_cases h : root < slots.size
    · exact h
    rw [getElem!_neg slots root h] at named
    contradiction
  intro i mem
  obtain ⟨k,_,eq⟩ := List.mem_range'.mp mem
  omega

structure Builder where
  slots : Array Slot
  positions : SlotNames slots := .ofSlots slots
  plan : Plan := {}
  before : Array Line := #[]
  entryFields : Std.HashMap (List String) String := {}
  viewInputs : Bool := false

@[inline] def Builder.push (b : Builder) (s : Slot) : Builder :=
  let positions := b.positions.push s
  {b with slots := b.slots.push s, positions}

@[inline] def Builder.position? (b : Builder) (name : String) := b.positions.val[name]?

def Builder.index (b : Builder) (name : String) : Result Nat :=
  requireSlot name (b.position? name)

/-- Bind the child slots of an opened product, reusing prior exposures. -/
def Builder.expose (b : Builder) (records : List Record) (d : Proc) (root : Nat) :
    Result (Builder × List Nat) := do
  if let some part := b.plan.product? root then return (b,part.fields)
  let parent := b.slots[root]!
  match named : parent.ty with
  | .named n args =>
    let some r := records.find? (·.name == n) | throw s!"unknown type '{n}'"
    unless r.canOpenAt d.layoutSite && r.cases.isEmpty do throw s!"'{n}' does not expose writable fields here"
    let fields := r.fieldsAt args
    let children := fields.zipIdx.map fun (f,j) =>
      let anchor := if (f.ty.scopeRoot? records).isNone then none
        else parent.origins.bind (r.fieldOrigin? j)
      ({ name := parent.name ++ "." ++ f.name, ty := f.ty, location := f.location, origins := anchor.map (.exact · ())
         placeHome := some (root,j) } : Slot)
    let indices := List.range' b.slots.size fields.length
    return ({b with
      slots := b.slots ++ children.toArray
      positions := b.positions.append children.toArray
      plan := b.plan.append ⟨root,indices⟩ (fieldAfter named)},indices)
  | _ => throw s!"'{parent.name}' has no fields"

/-- Follow a projected path through the product partition. -/
def Builder.place (b : Builder) (rs : List Record) (d : Proc) (root : Nat)
    (fields : List String) : Result (Builder × Nat) :=
  fields.foldlM (init := (b,root)) fun (state,parent) field => do
    let (i,_) ← FieldProjection.field rs d.layoutSite state.slots[parent]!.ty field
    let (state,children) ← state.expose rs d parent
    return (state,children[i]!)

/-- A fault may be the only use of a registered field. Expose it
    through the same typed, permission-checked partition as a drop. -/
def Builder.priorityPlaces (b : Builder) (rs : List Record) (d : Proc) : Result Builder := do
  let some (_,paths) := d.priorityFields? | return b
  Check.atSource d.location <| paths.toList.foldlM (init := b) fun state name => do
    if (state.position? name).isSome then return state
    let some (root,fields) := FieldProjection.path? name | throw s!"invalid unwind place '{name}'"
    let (root,fields) := FieldProjection.receiver state.positions.val.contains root fields
    let (state,_) ← state.place rs d (← state.index root) fields
    return state

/-- A specialized frame already binds opened fields, including their
    partition operations. Only an unbound path needs elaboration. -/
private def unboundPath? (declared : DeclaredSlots d) (token : String) : Option (String × List String) := do
  let (root,fields) ← FieldProjection.path? token
  guard (!(declared.val token).isSome)
  return FieldProjection.receiver (fun n => (declared.val n).isSome) root fields

private def sharedSequence (s : Slot) := s.ty.byteCarrier matches .bytes | .view false _ | .slice _

def borrowedOwnerRead? : String → Option String
  | "owner.load" => some "ref.load"
  | "owner.len" => some "ref.len"
  | _ => none

private def sequenceInput (site : Line) (token : String) : Option Slot → Bool
  | some s => s.live && sharedSequence s
  | none => match site.words with
    | op :: _ :: src :: _ => src == token &&
        (["slice.open","view.open","borrow.place","array.get","array.len",
         "buffer.borrow","buffer.len","buffer.capacity","compact.len","compact.last","cell.borrow","span.open"].contains op || (borrowedOwnerRead? op).isSome)
    | _ => false

private def readsSequence (site : Line) (token : String) (formal : Option Slot) : Ty → Bool
  | .named .. => formal.any fun f => f.live && f.ty.isTypedView
  | .array .. | .buf _ | .compact _ | .cell _ | .owner => sequenceInput site token formal
  | .slots _ => formal.isNone && match site.words with
    | "slots.has" :: src :: _ => src == token
    | op :: _ :: src :: _ => src == token &&
        ["slots.len","slots.capacity","slots.mask","slots.find","slots.borrow"].contains op
    | _ => false
  | _ => false

/-- Introduce a read or a loan for a projected operand. -/
def Builder.project (b : Builder) (site : Line) (token name : String) (fields : List String)
    (ty : Ty) (borrow : Bool) : Builder × String :=
  let temp := FieldProjection.actual token (site.words[1]?.getD "") b.slots.size
  let slot : Slot := {name := temp, ty := if borrow then .ref ty else ty, location := some site.location}
  let line := {site with content := FieldProjection.words temp name fields borrow}
  ({b.push slot with before := b.before.push line},temp)

def Builder.borrow (b : Builder) (site : Line) (token : String) (src : Slot) : Builder × String :=
  let temp := s!"borrow {token} at {b.slots.size}"
  let loan : Slot := {name := temp, ty := .ref src.ty, brand := src.brand, location := some site.location}
  let line : Line := {location := site.location, content := ["ref.local",temp,token]}
  ({b.push loan with before := b.before.push line},temp)

/-- Stored loans and noncopyable fields need their anchored homes.
    Other shared operands take snapshots or borrow the field directly. -/
private def canOpen (records : List Record) (origin : LayoutSite)
    (root : Slot) (shared : Bool) (fields : List String) :=
  (!shared || root.origins.isSome) && !(root.ty matches .ref _) &&
    (fields.foldlM (m := Option) (init := root.ty) fun t f => do
      let .named n args := t | none
      let r ← records.find? (·.name == n)
      guard (r.canOpenAt origin && r.cases.isEmpty)
      return (← r.fieldType? args f).2).any fun t =>
        !shared || t.isLoan || (t.owns && (t.useParams records .duplicate).isNone)

/-- Clearing a place or changing its auxiliary stack needs its original slot. -/
private def needsHome (site : Line) (token : String) := match site.words with
  | "clear" :: home :: _ | "save" :: home :: _ | "restore" :: _ :: home :: _ => home == token
  | _ => false

def Builder.fieldRef (b : Builder) (site : Line) (token root : String)
    (fields : List String) (ty : Ty) : Builder × String :=
  match b.entryFields[(FieldProjection.words "" root fields true).drop 2]? with
  | some ref => (b,ref)
  | none => b.project site token root fields ty true

def fieldActual (records : List Record) (d : Proc) (site : Line) (b : Builder)
    (token : String) (formal : Option Slot) (byValue : Bool)
    (declared : DeclaredSlots d := .direct d) : Result (Builder × String) := do
  let some (name,fields) := unboundPath? declared token | return (b,token)
  let some root := b.position? name | return (b,token)
  let ty := b.slots[root]!.ty
  unless FieldProjection.acceptsReceiver ty do return (b,token)
  let wantsRef := formal.any (fun s => s.ty matches .ref _)
  let usePlace := !byValue && !wantsRef
  -- An opened product binds all its children. A later operand can
  -- reuse one of those slots without walking the layout again.
  if usePlace && (b.position? token).isSome then return (b,token)
  if usePlace && canOpen records d.layoutSite b.slots[root]! (d.requiredReadOnly.contains root) fields then
    let (state,i) ← b.place records d root fields
    return (state,state.slots[i]!.name)
  let (_,t) ← FieldProjection.resolve records d.layoutSite ty fields
  if needsHome site token then throw s!"field '{token}' is read-only"
  if wantsRef || readsSequence site token formal t then
    return b.fieldRef site token name fields t
  if (t matches .array ..) && formal.any (fun f => f.ty.isExclusiveView) then
    throw s!"cannot edit the inline array '{token}' through a shared place"
  unless (t.useParams records .duplicate).isSome do throw s!"'{token}' cannot be copied from a shared place"
  return b.project site token name fields t false

def actual (records : List Record) (d : Proc) (site : Line) (b : Builder)
    (token : String) (formal : Option Slot) (byValue : Bool)
    (declared : DeclaredSlots d := .direct d) : Result (Builder × String) := do
  if formal.any (fun s => s.live && (s.ty matches .ref _)) then
    if let some i := b.position? token then
      let src := b.slots[i]!
      if !(src.ty matches .ref _) then return b.borrow site token src
  fieldActual records d site b token formal byValue declared

def measurePath? (path : List String) : Option (List String × String) := do
  let attr :: fields@(_ :: _) := path.reverse | none
  guard (attr == "len" || attr == "capacity" || attr == "tag")
  return (fields.reverse,attr)

def relevant (d : Proc) (line : Line) (declared : DeclaredSlots d := .direct d) : Bool := match line.words with
  | ["borrow.place",dst,src] =>
    (unboundPath? declared dst).isSome ||
      ((unboundPath? declared src).isSome && (declared.val dst).any sharedSequence)
  | "read.place" :: dst :: src :: fields =>
    (unboundPath? declared dst).isSome || (unboundPath? declared src).isSome ||
      (measurePath? (Continuation.split fields).1).isSome
  | "borrow.place" :: dst :: _ => (unboundPath? declared dst).isSome
  | "end loans" :: _ => false
  | _ :: args => args.any fun a => (unboundPath? declared a).any fun (root,_) =>
      (declared.val root).any (FieldProjection.acceptsReceiver ·.ty)
  | [] => false

def resolveArg (records : List Record) (d : Proc) (line : Line) (cmd : String)
    (declared : DeclaredSlots d := .direct d) (state : Builder × List String) (item : String × Nat) : Result (Builder × List String) := do
  let snapshot := (cmd == "set" || cmd == "dup") && item.2 == 1
  let (b,n) ← actual records d line state.1 item.1 none snapshot declared
  return (b,n :: state.2)

/-- Owner field loans use the reference form of the same memory read. -/
def placedOp (cmd : String) (args actual : List String) : String :=
  if args[1]? == actual[1]? then cmd else (borrowedOwnerRead? cmd).getD cmd

def resolvePlaces (records : List Record) (d : Proc) (line : Line) (b : Builder)
    (declared : DeclaredSlots d := .direct d) : Result (Builder × Line) := do
  unless relevant d line declared do return (b,line)
  if let [op,dst,arg] := line.words then
    if ["ref.local","set","dup"].contains op && !FieldProjection.candidate dst then
      if let some (root,fields) := unboundPath? declared arg then
        return (b,{line with content := FieldProjection.words dst root fields (op == "ref.local")})
  let cmd :: args := line.words | return (b,line)
  -- An explicit field projection opens only its destination. A whole
  -- sequence loan with a dotted source follows the operand route below.
  if cmd == "read.place" || cmd == "borrow.place" then
    if let some (root,fields) := unboundPath? declared args.head! then
      let (state,_) ← b.place records d (← b.index root) fields
      return (state,line)
    if cmd == "read.place" then return (b,line)
  let (b,names) ← args.zipIdx.foldlM (resolveArg records d line cmd declared) (b,[])
  let actual := names.reverse
  return (b,{line with content := placedOp cmd args actual :: actual})

/-- A typed range on resident elements first borrows the same whole
    descriptor as an unprojected call. Its checked open counts elements. -/
def lendsRange (src dst : Ty) : Bool :=
  (inline src.sliceElement?).any dst.viewsElement

/-- An implicit loan keeps the lender's identity for the frame check. -/
def Builder.lend (b : Builder) (line : Line) (src : Slot) (ty : Ty) : Builder :=
  let j := b.slots.size
  let name := s!"element loan {j}"
  let slot : Slot := {name, ty, brand := src.brand, location := some line.location}
  let loan : Line := {location := line.location, content := ["lend elements",name,src.name]}
  {b.push slot with viewInputs := true, before := b.before.push loan}

/-- Before opening a byte window on resident octets, borrow the
    elements with the same access mode as the destination. -/
def windowParent (dst : Ty) : Ty :=
  if dst.isByteView then .view dst.isExclusiveView .octet else dst

/-- Read a size or variant tag through the same field address as a direct
    storage operation. Nominal members retain their declared meaning. -/
def Builder.storageReader? (b : Builder) (rs : List Record) (d : Proc)
    (src : String) (path : List String) : Option (String × List String × Ty × String) := do
  let scope := OperandScope.fromNames d b.slots b.positions
  let (root,path) := scope.projection src path
  let (keys,attr) ← measurePath? path
  let ty := (← scope.find? root).ty
  let (_,member) ← (FieldProjection.resolve rs d.layoutSite ty keys).toOption
  let address := Ty.ref member
  guard ((storageMeasure? address attr).isSome ||
    (attr == "tag" && (address.tagAccess? (findDecl? rs Record.name) d.origin).isSome))
  return (root,keys,member,attr)

def operation (records : List Record) (d : Proc) (site : Line) (initial : Builder)
    (declared : DeclaredSlots d := .direct d) : Result (Builder × Line) := do
  let (b,line) ← resolvePlaces records d site initial declared
  if let "read.place" :: dst :: src :: keys := line.words then
    let (path,edge) := Continuation.split keys
    if let some (root,fields,ty,attr) := b.storageReader? records d src path then
      let token := String.intercalate "." (root :: fields)
      let (b,ref) := b.fieldRef line token root fields ty
      return (b,{line with content := ["read.place",dst,ref,attr] ++ edge})
  let "view.open" :: dst :: root :: args := line.words | return (b,line)
  let src := b.slots[← b.index root]!
  if src.ty.isWindow then return (b,line)
  let ty := windowParent b.slots[← b.index dst]!.ty
  unless lendsRange src.ty ty do return (b,line)
  let b := b.lend line src ty
  return (b,{line with content := ["view.open",dst,b.slots.back!.name] ++ args})

structure Expansion where
  decl : Proc
  added : List Slot

def finish (d : Proc) (b : Builder) (lines : Array Line) : Expansion := Id.run do
  let normalized := if b.plan.products.isEmpty then lines else lines.map fun l => Id.run do
    let op :: name :: root :: fields := l.words | return l
    unless op == "read.place" || op == "borrow.place" do return l
    let (path,edge) := Continuation.split fields
    let opened := fun key => (b.position? key).any fun i => b.slots[i]!.placeHome.isSome
    let (base,tail) := FieldProjection.home opened root path
    return {l with content := op :: name :: base :: (tail ++ edge)}
  let added := (b.slots.extract d.slots.length b.slots.size).toList
  return ⟨{d with locals := d.locals ++ added, body := normalized}, added⟩

end PlaceOperands
end Vive.Core.Check
