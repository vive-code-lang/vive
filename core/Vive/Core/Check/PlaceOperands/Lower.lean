-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceOperands.Plan
import Vive.Core.IR.ExitMasks
import Vive.Core.IR.Operands
import Vive.Core.SourceScope
import Vive.Core.ValueInputs

/-! Lower a field partition into transfer spans around whole-product
    instructions, then resolve links to their relocated destinations. -/
namespace Vive.Core.Check.PlaceOperands

private structure Transfer where
  parent : Nat
  before : Bool
  yes : Bool
  no : Bool

private def transfers (plan : Plan) (scope : ProcedureScope) (d : Proc) : Instr → List Transfer
  | .ret ok => d.withExitMask ok plan.products.size fun kept =>
    Analysis.Indexed.filterMap d.args fun i s =>
      if plan.contains i && kept s.name then some ⟨i,true,false,false⟩ else none
  | .step (.call name _ args _) .. => Id.run do
    let some target := findDecl? scope.procs Proc.name name | return []
    return target.withExitMasks (min plan.products.size args.length) fun yes no =>
      (args.zip target.args).filterMap fun (i,s) =>
        if plan.contains i then some ⟨i,s.live,yes s.name,no s.name⟩ else none
  | .step op .. => op.foldOperands [] (fun ts role i =>
    if !plan.contains i || ts.any (fun (e : Transfer) => e.parent == i) then ts else
    let input := role matches .read | .take | .update | .address
    let output := role matches .read | .write | .update | .address
    ⟨i,input,output,input⟩ :: ts) (fun ts _ => ts)
  | _ => []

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

/-- Live children of a partition occupy their parent's position in
    the fault order, in the order of an ordinary whole-record drop. -/
private def releaseHomes (plan : Plan) (i : Nat) : List Nat :=
  match _found : plan.product? i with
  | none => [i]
  | some p => i :: p.fields.attach.reverse.flatMap (fun child => releaseHomes plan child.val)
termination_by plan.remaining i
decreasing_by exact Plan.child_lt _found child.property

private def releaseDefaults (plan : Plan) (slots : Array Slot) : List (List Nat) := Id.run do
  let mut order := []
  for h : i in [:slots.size] do
    if slots[i].placeHome.isNone then
      order := releaseHomes plan i :: order
  return order

def orderedLine (plan : Plan) (slots : Array Slot) (ins : Instr) (line : Line)
    (defaults : Thunk (List (List Nat)) := Thunk.mk fun _ => releaseDefaults plan slots)
    (fields? : Option (Nat × Array String) := none) : Line :=
  if ins matches .fault | .step (.call ..) .. then
    let priorities := if line.priorities.isEmpty then defaults.get else
      let groups : List (List Nat) := match fields? with
        | none => line.priorities
        | some (first,paths) => line.priorities.map fun (group : List Nat) => group.filterMap fun i =>
          if i < first then some i else do
            let name ← paths[i-first]?
            slots.findIdx? (·.name == name)
      let explicit := groups.map fun group => group.flatMap (releaseHomes plan)
      let requested := groups.flatten
      explicit ++ defaults.get.filter (fun group => !requested.contains group.head!)
    {line with priorities}
  else line

def assemble (plan : Plan) (scope : ProcedureScope) (d : Proc) (code : Array Instr) : Block × Array Nat := Id.run do
  let frame := ValueInputs.bodyScope d
  let slots := frame.slots.toArray
  let mut b := Block.initial plan d slots
  let defaults := Thunk.mk fun _ => releaseDefaults plan slots
  let mut starts := #[]
  for h : pc in [:code.size] do
    starts := starts.push b.ops.size
    let line := orderedLine plan slots code[pc] d.body[pc]! defaults d.priorityFields?
    b := b.emit plan scope frame slots code[pc] line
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
