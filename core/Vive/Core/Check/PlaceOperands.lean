-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Structural
import Vive.Core.Aliases
import Vive.Core.SourceScope
import Vive.Core.FieldProjection
import Vive.Core.Check.Operands
import Vive.Core.TypeBindings
import Vive.Core.ValueInputs
import Vive.Source.Call

namespace Vive.Core.Check.PlaceOperands

/-- Each opened product is a partition of its original storage. The leaf slots
    use ordinary per-edge custody, including until a consumed field is refilled. -/
structure Product where
  parent : Nat
  fields : List Nat
  deriving Inhabited, Repr

/-- Field slots are allocated after their parent. This ordering makes
    recursive packing and unpacking finite, including nested products. -/
structure Plan where
  products : List Product := []
  forward : ∀ p ∈ products, ∀ i ∈ p.fields, p.parent < i := by simp

instance : Inhabited Plan := ⟨{}⟩

def Plan.append (plan : Plan) (p : Product) (fresh : ∀ i ∈ p.fields, p.parent < i) : Plan :=
  ⟨plan.products ++ [p], List.forall_mem_append.mpr ⟨plan.forward, by simpa using fresh⟩⟩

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
  viewInputs : Bool := false

@[inline] def Builder.push (b : Builder) (s : Slot) : Builder :=
  {b with slots := b.slots.push s, positions := b.positions.push s}

@[inline] def Builder.position? (b : Builder) (name : String) := b.positions.val[name]?

def Builder.index (b : Builder) (name : String) : Result Nat :=
  requireSlot name (b.position? name)

/-- Bind the child slots of an opened product, reusing prior exposures. -/
def Builder.expose (b : Builder) (records : List Record) (d : Proc) (root : Nat) :
    Result (Builder × List Nat) := do
  if let some part := b.plan.products.find? (·.parent == root) then return (b,part.fields)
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

/-- A specialized frame already binds opened fields, including their
    partition operations. Only an unbound path needs elaboration. -/
private def unboundPath? (d : Proc) (token : String) : Option (String × List String) := do
  let path ← FieldProjection.path? token
  guard (!(FieldProjection.declaredSlot? d token).isSome)
  return path

/-- A read-only sequence operand keeps its original storage as the lender. -/
private def readsSequence (site : Line) (token : String) (formal : Option Slot) (ty : Ty) : Bool :=
  match formal with
  | some f => f.live && match ty with
    | .named .. => f.ty.isTypedView
    | .array .. | .buf _ => (f.ty.byteCarrier matches .bytes | .view false _ | .slice _)
    | _ => false
  | none => match site.words with
    | "slots.has" :: source :: _ => source == token && (ty matches .slots _)
    | op :: _ :: source :: _ => source == token && match ty with
      | .slots _ => ["slots.len","slots.capacity","slots.mask","slots.find","slots.borrow"].contains op
      | .array .. | .buf _ => ["slice.open","view.open","array.get"].contains op
      | _ => false
    | _ => false

/-- Introduce a read or a loan for a projected operand. -/
def Builder.project (b : Builder) (site : Line) (token name : String) (fields : List String)
    (ty : Ty) (borrow : Bool) : Builder × String :=
  let temp := FieldProjection.actual token (site.words[1]?.getD "") b.slots.size
  let slot : Slot := {name := temp, ty := if borrow then .ref ty else ty, location := some site.location}
  let op := if borrow then "borrow.place" else "read.place"
  let line := {site with content := [op,temp,name] ++ fields}
  ({b.push slot with before := b.before.push line},temp)

def Builder.borrow (b : Builder) (site : Line) (token : String) (ty : Ty) : Builder × String :=
  let temp := s!"borrow {token} at {b.slots.size}"
  let loan : Slot := {name := temp, ty := .ref ty, location := some site.location}
  let line : Line := {location := site.location, content := ["ref.local",temp,token]}
  ({b.push loan with before := b.before.push line},temp)

/-- Opening leaves requires a writable product at every step. -/
private def canOpen (records : List Record) (origin : LayoutSite) (ty : Ty) (fields : List String) :=
  !(ty matches .ref _) && (fields.foldlM (m := Option) (init := ty) fun t f => do
    let .named n args := t | none
    let r ← records.find? (·.name == n)
    guard (r.canOpenAt origin && r.cases.isEmpty)
    return (← (r.fieldsAt args).find? (·.name == f)).ty).isSome

def fieldActual (records : List Record) (d : Proc) (site : Line) (b : Builder)
    (token : String) (formal : Option Slot) (byValue : Bool) : Result (Builder × String) := do
  let some (name,fields) := unboundPath? d token | return (b,token)
  let some root := b.position? name | return (b,token)
  let ty := b.slots[root]!.ty
  unless FieldProjection.acceptsReceiver ty do return (b,token)
  let wantsRef := formal.any (fun s => s.ty matches .ref _)
  if !byValue && !wantsRef && canOpen records d.layoutSite ty fields then
    let (state,i) ← b.place records d root fields
    return (state,state.slots[i]!.name)
  let (_,t) ← FieldProjection.resolve records d.layoutSite ty fields
  if wantsRef || readsSequence site token formal t then
    return b.project site token name fields t true
  if (t matches .array ..) && formal.any (fun f => f.ty.isExclusiveView) then
    throw s!"cannot edit the inline array '{token}' through a shared place"
  unless (t.useParams records .duplicate).isSome do throw s!"'{token}' cannot be copied from a shared place"
  return b.project site token name fields t false

def actual (records : List Record) (d : Proc) (site : Line) (b : Builder)
    (token : String) (formal : Option Slot) (byValue : Bool) : Result (Builder × String) := do
  if formal.any (fun s => s.live && (s.ty matches .ref _)) then
    if let some i := b.position? token then
      let ty := b.slots[i]!.ty
      if !(ty matches .ref _) then return b.borrow site token ty
  fieldActual records d site b token formal byValue

def relevant (d : Proc) (line : Line) : Bool := match line.words with
  | "read.place" :: dst :: _ | "borrow.place" :: dst :: _ => (unboundPath? d dst).isSome
  | "end loans" :: _ => false
  | _ :: args => args.any fun a => (unboundPath? d a).any fun (root,_) =>
      FieldProjection.recordReceiver d root
  | [] => false

def resolveArg (records : List Record) (d : Proc) (line : Line) (cmd : String)
    (state : Builder × List String) (item : String × Nat) : Result (Builder × List String) := do
  let snapshot := (cmd == "set" || cmd == "dup") && item.2 == 1
  let (b,n) ← actual records d line state.1 item.1 none snapshot
  return (b,n :: state.2)

def resolvePlaces (records : List Record) (d : Proc) (line : Line) (b : Builder) : Result (Builder × Line) := do
  unless relevant d line do return (b,line)
  if let [op,dst,arg] := line.words then
    if ["ref.local","set","dup"].contains op && !FieldProjection.candidate dst then
      if let some (root,fields) := FieldProjection.path? arg then
        let read := if op == "ref.local" then "borrow.place" else "read.place"
        return (b,{line with content := [read,dst,root] ++ fields})
  let cmd :: args := line.words | return (b,line)
  -- The source already names its root and fields separately. Open only
  -- the destination, whose dotted name becomes the new field slot.
  if cmd == "read.place" || cmd == "borrow.place" then
    let some (root,fields) := unboundPath? d args.head! | return (b,line)
    let (state,_) ← b.place records d (← b.index root) fields
    return (state,line)
  let (b,names) ← args.zipIdx.foldlM (resolveArg records d line cmd) (b,[])
  return (b,{line with content := cmd :: names.reverse})

/-- A typed range on resident elements first borrows the same whole
    descriptor as an unprojected call. Its checked open counts elements. -/
def lendsRange (src dst : Ty) : Bool :=
  if let .view _ t := dst then src.sliceElement? == some t else false

def Builder.lend (b : Builder) (line : Line) (src : String) (ty : Ty) (elements : Bool) : Builder :=
  let j := b.slots.size
  let name := if elements then s!"element loan {j}" else s!"octet loan {j}"
  let op := if elements then "lend elements" else "lend octets"
  let slot : Slot := {name, ty, location := some line.location}
  let loan : Line := {location := line.location, content := [op,name,src]}
  {b.push slot with viewInputs := true, before := b.before.push loan}

/-- Before opening a byte window on resident octets, borrow the
    elements with the same access mode as the destination. -/
def windowParent (dst : Ty) : Ty :=
  if dst.isByteView then .view dst.isExclusiveView .octet else dst

def operation (records : List Record) (d : Proc) (site : Line) (initial : Builder) : Result (Builder × Line) := do
  let (b,line) ← resolvePlaces records d site initial
  let "view.open" :: dst :: root :: args := line.words | return (b,line)
  let src ← b.index root
  if b.slots[src]!.ty.isWindow then return (b,line)
  let ty := windowParent b.slots[← b.index dst]!.ty
  unless lendsRange b.slots[src]!.ty ty do return (b,line)
  let b := b.lend line root ty true
  return (b,{line with content := ["view.open",dst,b.slots.back!.name] ++ args})

structure Expansion where
  decl : Proc
  added : List Slot

def finish (d : Proc) (b : Builder) (lines : Array Line) : Expansion := Id.run do
  let normalized := if b.plan.products.isEmpty then lines else lines.map fun l => Id.run do
    let op :: name :: root :: fields := l.words | return l
    unless op == "read.place" || op == "borrow.place" do return l
    let mut base := root
    let mut tail := fields
    for component in fields do
      let child := base ++ "." ++ component
      unless b.positions.val.contains child do break
      base := child
      tail := tail.drop 1
    return {l with content := [op,name,base] ++ tail}
  let added := (b.slots.extract d.slots.length b.slots.size).toList
  return ⟨{d with locals := d.locals ++ added, body := normalized}, added⟩

private structure Transfer where
  parent : Nat
  before : Bool
  yes : Bool
  no : Bool

private def transfers (plan : Plan) (scope : ProcedureScope) (d : Proc) : Instr → List Transfer
  | .ret ok => d.args.zipIdx.filterMap fun (s,i) =>
    if plan.products.any (·.parent == i) && d.liveOnExit ok s then some ⟨i,true,false,false⟩ else none
  | .step (.call name _ args _) .. => Id.run do
    let some target := findDecl? scope.procs Proc.name name | return []
    return (args.zip target.args).filterMap fun (i,s) =>
      if plan.products.any (·.parent == i) then some ⟨i,s.live,target.liveOnExit true s,target.liveOnExit false s⟩
      else none
  | .step op .. => op.foldOperands [] (fun ts role i =>
    if !plan.products.any (·.parent == i) || ts.any (fun (e : Transfer) => e.parent == i) then ts else
    let input := role matches .read | .take | .update | .address
    let output := role matches .read | .write | .update | .address
    ⟨i,input,output,input⟩ :: ts) (fun ts _ => ts)
  | _ => []

def Plan.remaining (plan : Plan) (i : Nat) :=
  (plan.products.map Product.parent).max?.getD 0 + 1 - i

theorem Plan.child_lt {plan : Plan} (found : plan.products.find? (·.parent == i) = some p)
    (member : j ∈ p.fields) : plan.remaining j < plan.remaining i := by
  have part := List.mem_of_find?_eq_some found
  have bound := List.le_max?_getD_of_mem (k := 0) (List.mem_map_of_mem (f := Product.parent) part)
  have chosen := List.find?_some found
  have eq : p.parent = i := eq_of_beq chosen
  have next := plan.forward p part j member
  unfold remaining
  omega

def parts (plan : Plan) (i : Nat) (pack : Bool) : List Op :=
  match found : plan.products.find? (·.parent == i) with
  | none => []
  | some p =>
    let children := p.fields.attach.flatMap (fun child => parts plan child.val pack)
    if pack then children ++ [.pack i p.fields] else .unpack i p.fields :: children
termination_by plan.remaining i
decreasing_by exact Plan.child_lt found child.property

private def source (names : Array Slot) (loc : String) (op : Op) : Line :=
  let words := match op with
    | .pack i fs => "pack" :: names[i]!.name :: fs.map (names[·]!.name)
    | .unpack i fs => "unpack" :: names[i]!.name :: fs.map (names[·]!.name)
    | _ => []
  {location := loc, content := .text words}

/-- A control edge names either an input instruction to relocate
    or the first already allocated instruction of an inserted span. -/
inductive Target where
  | original (pc : Nat)
  | inserted (pc : Nat)
  deriving Inhabited

def Target.resolve (starts : Array Nat) : Target → Nat
  | .original pc => starts[pc]!
  | .inserted pc => pc

abbrev Link := Nat × Target × Target

structure Block where
  ops : Array Instr := #[]
  lines : Array Line := #[]
  links : List Link := []

def Block.append (b : Block) (ins : Instr) (line : Line) : Block :=
  let ⟨ops,lines,links⟩ := b
  ⟨ops.push ins,lines.push line,links⟩

def Block.linear (b : Block) (actions : List Op) (slots : Array Slot) (loc : String) : Block :=
  actions.foldl (fun out op =>
    let next := out.ops.size + 1
    out.append (.step op next next) (source slots loc op)) b

def Block.edge (b : Block) (actions : List Op) (target : Nat) (slots : Array Slot)
    (loc : String) : Target × Block :=
  if actions.isEmpty then (.original target,b) else
    let start := b.ops.size
    let out := b.linear actions slots loc
    let exit := Target.original target
    (.inserted start,{out with links := (out.ops.size-1,exit,exit) :: out.links})

/-- Initial field projections for live inputs precede all relocated instructions. -/
def Block.initial (plan : Plan) (d : Proc) (slots : Array Slot) : Block :=
  let entry := d.args.zipIdx.flatMap fun (s,i) => if s.live then parts plan i false else []
  { ops := entry.zipIdx.toArray.map fun (op,i) => .step op (i+1) (i+1)
    lines := (entry.map (source slots d.location)).toArray }

/-- Build a span from its required input and output field transfers.
    The original operation and the last transfer of each arm leave
    links to patch once all original PCs have an address. -/
@[inline] def Block.span (b : Block) (slots : Array Slot) (ins : Instr) (line : Line)
    (ops : List Op) (arms : Bool → List Op) : Block :=
  let before := b.linear ops slots line.location
  let atOp := before.ops.size
  let b := before.append ins line
  match ins with
  | .step op yes no =>
    let (a,body) := b.edge (arms true) yes slots line.location
    let (c,body) := if op.canTakeFailure then body.edge (arms false) no slots line.location else (a,body)
    {body with links := (atOp,a,c) :: body.links}
  | .jump dest => {b with links := (atOp,.original dest,.original dest) :: b.links}
  | _ => b

def Block.emit (b : Block) (plan : Plan) (scope : ProcedureScope) (frame : Proc)
    (slots : Array Slot) (ins : Instr) (line : Line) : Block :=
  let ts := transfers plan scope frame ins
  let ops := ts.flatMap (fun t => if t.before then parts plan t.parent true else [])
  let arms := fun (ok : Bool) => ts.flatMap fun t => if (if ok then t.yes else t.no) then parts plan t.parent false else []
  b.span slots ins line ops arms

def assemble (plan : Plan) (scope : ProcedureScope) (d : Proc) (code : Array Instr) : Block × Array Nat := Id.run do
  let frame := ValueInputs.bodyScope d
  let slots := frame.slots.toArray
  let mut b := Block.initial plan d slots
  let mut starts := #[]
  for h : pc in [:code.size] do
    starts := starts.push b.ops.size
    b := b.emit plan scope frame slots code[pc] d.body[pc]!
  return (b,starts)

def patch (starts : Array Nat) (ops : Array Instr) (link : Link) : Array Instr :=
  let (i,a,c) := link
  match ops[i]! with
  | .step op .. => ops.set! i (.step op (a.resolve starts) (c.resolve starts))
  | .jump _ => ops.set! i (.jump (a.resolve starts))
  | _ => ops

/-- Ordinary block edges carry the open fields. Whole-value instructions
    materialize a product for their duration. Both exits restore the callee's
    declared state. Reading an incomplete product fails ordinary pack admission. -/
def lower (plan : Plan) (scope : ProcedureScope) (d : Proc) (code : Array Instr) : Proc × Array Instr :=
  if plan.products.isEmpty then (d,code) else
    let (b,starts) := assemble plan scope d code
    let ops := b.links.foldl (patch starts) b.ops
    ({d with body := b.lines, labels := d.labels.map fun (n,i) => (n,starts[i]!)},ops)

end Vive.Core.Check.PlaceOperands
