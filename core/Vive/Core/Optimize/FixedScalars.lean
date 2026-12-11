-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Core.SSA.Build
import Vive.Core.SlotUse

namespace Vive.Core.FixedScalars

private def scalarArray : Ty → Bool
  | .array _ elem => elem.isScalar
  | _ => false

private structure Usage where
  privateSlot : Bool
  writes : Nat := 0
  accesses : Option (List Nat) := none
  deriving Inhabited

private structure Uses where
  slots : Array Usage
  edges : Array Nat

/-- A forwarded slot, an address or a field in a parent exposes storage.
    A cell loan is inspected along with its projection and close below. -/
private def Usage.visit (u : Usage) (pc : Nat) (role : IR.Role) (cell : Bool) : Usage :=
  let privateSlot := u.privateSlot && !(role == .actual || (role == .address && !cell))
  let writes := if role == .read || role == .address then u.writes else u.writes+1
  {privateSlot, writes, accesses := if privateSlot then u.accesses.map (pc :: ·) else none}

/-- Index accesses to eligible roots once. Every subsequent candidate sees
    only its own operations, even with many arrays in the same procedure. -/
private def inventory? (p : CheckedProc) (lookup? : Op → Option Nat := fun _ => none) : Option Uses := do
  let n := p.decl.args.length
  let slots := p.decl.slots.toArray
  let mut usage : Array Usage := slots.mapIdx fun i s =>
    let privateSlot := i >= n && s.placeHome.isNone && s.byteSource.isNone
    {privateSlot, accesses := if privateSlot && scalarArray s.ty then some [] else none}
  for s in slots do
    if let some (parent,_) := s.placeHome then usage := usage.set! parent {privateSlot := false}
  let mut edges := Array.replicate p.code.size 0
  for h : pc in [:p.code.size] do
    let ins := p.code[pc]
    for dst in Instr.successors ins do edges := edges.modify dst (· + 1)
    let .step op .. := ins | continue
    guard (!op.implicitFrame)
    let result := lookup? op
    let visit := fun (xs : Array Usage) role i =>
      let role := if result == some i then .write else role
      xs.modify i (·.visit pc role (op matches .borrowCell ..))
    usage := SlotUse.fold op usage visit
  return ⟨usage,edges⟩

private def scalarRead? (p : CheckedProc) (uses : Uses) (ptr pc : Nat) : Option (Nat × Nat) := do
  guard (uses.slots[ptr]!.privateSlot && uses.edges[pc]! == 1)
  let .step (.scalar dst (.project r path)) close _ ← p.code[pc]? | none
  guard (r == ptr && path.indirect && path.fieldsRev.isEmpty && uses.edges[close]! == 1)
  let .step (.drop r) _ _ ← p.code[close]? | none
  guard (r == ptr)
  return (dst,close)

/-- Private scalar arrays that can be represented by a pointer to a selected
    constant row. Each initialization selects a complete table entry. Every
    reference reads its cell and closes before reaching another operation. -/
def borrowedRows (p : CheckedProc) (complete : String → Bool) : Std.HashSet Nat := Id.run do
  unless p.decl.locals.any (fun s => scalarArray s.ty) do return {}
  let lookup? : Op → Option Nat
    | .call name _ [_,dst] [] => if complete name then some dst else none
    | _ => none
  unless p.code.any (fun ins => match ins with
    | .step op .. => (lookup? op).isSome
    | _ => false) do return {}
  let some uses := inventory? p lookup? | return {}
  let mut rows := {}
  for h : i in [:uses.slots.size] do
    let slot := uses.slots[i]
    let some refs := slot.accesses | continue
    if slot.writes == 0 then continue
    if refs.all (fun pc => match p.code[pc]! with
      | .step (.borrowCell ref src _) yes _ => src == i && (scalarRead? p uses ref yes).isSome
      | .step op .. => lookup? op == some i
      | _ => false) then rows := rows.insert i
  return rows

private def discarded (p : CheckedProc) (pc item : Nat) : Bool :=
  match p.code[pc]? with
  | some (.step (.clear id) ..) | some (.step (.drop id) ..) => id == item
  | _ => false

private structure Cell where
  reads : List (Nat × Nat) := []
  writes : List (Nat × Nat) := []

structure Edit where
  replacement : Option Op := none
  reads : Nat := 0
  writes : Nat := 0
  deriving Inhabited

structure Plan where
  elem : Ty
  edits : Array (Nat × Edit) := #[]
  fills : Array Nat := #[]
  homes : Nat := 0

private def Plan.add (plan : Plan) (pc : Nat) (edit : Edit := {}) :=
  {plan with edits := plan.edits.push (pc,edit)}

/-- Use a read's private scalar destination as the home for this array
    cell. Every earlier update must precede the destination's live range. -/
private def Plan.withCell? (start : Plan) (cell : Cell) (uses : Uses) (live : Thunk (Array Nat)) : Option Plan := do
  if cell.reads.isEmpty then return cell.writes.foldl (fun out w => out.add w.1) start
  let conflicts : BitMask := cell.writes.foldl (fun mask (pc,_) => mask ||| live.get[pc]!) 0
  let (_,home) ← cell.reads.find? fun (_,dst) =>
    let use := uses.slots[dst]!
    use.privateSlot && use.writes == 1 && !conflicts.contains dst
  let bit := BitMask.bit home
  let mut plan := {start with homes := start.homes ||| bit}
  for (pc,dst) in cell.reads do
    let op := if dst == home then none else some (Op.readPlace dst home plan.elem {})
    plan := plan.add pc {replacement := op, reads := bit}
  for (pc,src) in cell.writes do
    plan := plan.add pc {replacement := some (Op.readPlace home src plan.elem {}), writes := bit}
  return plan

private structure ArrayUses where
  plan : Plan
  cells : Std.HashMap Nat Cell := {}

private def ArrayUses.updateCell (uses : ArrayUses) (index : UInt64) (record : Cell → Cell) :=
  {uses with cells := uses.cells.alter index.toNat fun old => some (record (old.getD {}))}

private def array? (p : CheckedProc) (uses : Uses) (live : Thunk (Array Nat))
    (root count : Nat) (elem : Ty) : Option Plan := do
  let refs ← uses.slots[root]!.accesses
  let array ← refs.foldlM collect {plan := {elem}}
  let plan ← array.cells.foldM (fun plan _ cell => plan.withCell? cell uses live) array.plan
  guard (plan.homes != 0 && !plan.fills.isEmpty)
  return plan.fills.foldl (fun out pc => out.add pc {writes := out.homes}) plan
where
  collect (array : ArrayUses) (pc : Nat) : Option ArrayUses := do
    let .step op yes _ := p.code[pc]! | return array
    let plan := array.plan
    match op with
    | .object (.fill dst _ length) =>
      guard (dst == root && length == count)
      return {array with plan := {plan with fills := plan.fills.push pc}}
    | .clear dst | .drop dst =>
      guard (dst == root)
      return {array with plan := plan.add pc}
    | .exchange dst (.lit i) item =>
      guard (dst == root && i.toNat < count && uses.slots[item]!.privateSlot && discarded p yes item)
      return array.updateCell i fun cell => {cell with writes := (pc,item) :: cell.writes}
    | .borrowCell ref src (.lit i) =>
      guard (src == root && i.toNat < count)
      let (dst,close) ← scalarRead? p uses ref yes
      let array := {array with plan := (plan.add pc).add close}
      return array.updateCell i fun cell => {cell with reads := (yes,dst) :: cell.reads}
    | _ => none

private def candidates (p : CheckedProc) (live : Thunk (Array Nat)) : List Plan := Id.run do
  unless p.decl.locals.any (fun s => scalarArray s.ty) do return []
  let some uses := inventory? p | return []
  let first := p.decl.args.length
  return Analysis.Indexed.filterMap p.decl.locals fun i slot => do
    let .array n ty := slot.ty | none
    array? p uses live (first+i) n ty

private def changes (plans : List Plan) : Std.HashMap Nat Edit :=
  plans.foldl (fun out plan => plan.edits.foldl (fun a (pc,e) => a.insert pc e) out) {}

/-- Follow both exits of every call, including reentry through a backedge.
    Source lifetimes and cell lifetimes are computed independently. -/
private def needed (code : Array Instr) (plans : List Plan) : Array Nat :=
  let edits := changes plans
  backwardBits code fun pc live =>
    let after := (Instr.successors code[pc]!).foldl (fun r i => r ||| live[i]!) 0
    let e := edits.getD pc {}
    e.reads ||| BitMask.without after e.writes

/-- One source PC can initialize one live cell. Other reads must follow an
    update on every path. Keep the array when several defaults are observed. -/
private def initialize? (plan : Plan) (p : CheckedProc) (cellLive : Array Nat) (source : Thunk (Array Nat)) : Option Plan := do
  let mut out := plan
  for pc in plan.fills do
    let .step (.object (.fill _ init _)) next _ ← p.code[pc]? | none
    let mask := cellLive[next]! &&& plan.homes
    if mask == 0 then continue
    guard (mask &&& (mask-1) == 0 && source.get[pc]! &&& mask == 0)
    out := out.add pc {replacement := some (Op.readPlace mask.log2 init plan.elem {})}
  return out

/-- A replacement keeps its source PC and takes the known successful edge. -/
def install (code : Array Instr) (plans : List Plan) : Array Instr :=
  let edits := changes plans
  code.mapIdx fun pc ins => match ins, edits[pc]? with
    | .step _ yes _, some ⟨none,_,_⟩ => .jump yes
    | .step _ yes _, some ⟨some op,_,_⟩ => .step op yes yes
    | _, _ => ins

/-- A single live home can reuse a wide frame's persistent index.
    Merge simultaneous homes together with a bitset operation. -/
private def withHomes (row : Occupancy) (added : Nat) : Occupancy :=
  if added == 0 then row
  else if added &&& (added-1) == 0 then row.set added.log2 true
  else Occupancy.narrow (row.mask ||| added)

def lower (p : CheckedProc) (retained : String → List Nat) : CheckedProc := Id.run do
  let source := Thunk.mk fun _ => SlotUse.liveBefore p (fun _ => false)
  let plans := candidates p source
  if plans.isEmpty then return p
  let live := needed p.code plans
  let ready := plans.filterMap fun plan => initialize? plan p live source
  if ready.isEmpty then return p
  let homes := ready.foldl (fun out plan => out ||| plan.homes) 0
  let occupancy := p.occupancy.mapIdx fun pc row => withHomes row (live[pc]! &&& homes)
  return {p.withCode (install p.code ready) retained with occupancy}

end Vive.Core.FixedScalars
