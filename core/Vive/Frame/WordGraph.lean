-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Check.Capabilities
import Vive.Optimize.LiveBlocks

namespace Vive.Frame.WordGraph

abbrev Instruction := Language.Instr Standard.Op Standard.Cut

/-- A data-flow view of contiguous word and owner operands. Native analyses
    use the original PCs and the occupancy facts supplied by the Core checker. -/
structure View where
  proc : Values.CheckedProc
  entry : Standard.Ctx
  exits : Standard.Ctx × Standard.Ctx
  code : Array (Option Instruction)

open Values

/-- Embed the data and protocol state of a checked boundary in the scheduler model. -/
private def boundary (p : Proc) (live : Slot → Bool) (caps : Standard.Ctx) : Option Standard.Ctx := do
  let slots ← p.args.mapM fun s => do
    let kind ← match s.ty with
      | .word => pure System.Kind.word
      | .owner => pure System.Kind.owner
      | _ => none
    return if live s then kind else .vacant
  return ((slots,caps.1.2),caps.2)

/-- Instructions that operate directly on a bank have the same operands in the model. -/
private def operation (p : Proc) : Op → Option Standard.Op
  | .protocol op => some op
  | .bank op => some (.inl (.system op))
  | .set dst a => system (.set dst a)
  | .countZeros .low dst a => system (.ctz dst a)
  | .bin f dst a b => system (.bin f dst a b)
  | .cmp f a b => system (.test f a b)
  | .move src dst => system (.move src dst)
  | .drop i => system (if p.args[i]!.ty == .owner then .release i else .clear i)
  | .alloc dst n => system (.allocate dst n)
  | .reserve i n => system (.grow i n)
  | .load dst i n => system (.load dst i n)
  | .store i n a => system (.store i n a)
  | _ => none
where system (op : System.Op) := some (.inl (.system op))

private def instruction (p : CheckedProc) (lookup : String → Option (Nat × Proc)) (pc : Nat) : Option Instruction := do
  match p.code[pc]! with
  | .ret ok => pure (.ret ok)
  | .jump dst => pure (.jump dst)
  | .step .choice a b => pure (.branch a b)
  | .step (.call name _ slots []) a b => do
    let (id,callee) ← lookup name
    guard (slots == List.range slots.length)
    let cut ← (Capabilities.callCut p pc callee).toOption
    if p.decl.body[pc]!.tailCall && slots.length == p.decl.args.length then return .tail id
    return .call ((slots.length,cut.1.2),cut.2) id a b
  | .step .joinStart .. => do
    guard p.decl.body[pc]!.totalFork
    let site ← (Parallel.site p pc).toOption
    guard (site.left.slots ++ site.right.slots == List.range p.decl.args.length)
    let (l,left) ← lookup site.left.name
    let (r,right) ← lookup site.right.name
    let cut ← (Capabilities.forkCut p site left right).toOption
    return .fork ((site.left.slots.length,cut.1.2),cut.2) l r site.both site.neither
  | .step op a b => return .step (← operation p.decl op) a b
  | .fault => none

partial def view (p : CheckedProc) (lookup : String → Option (Nat × Proc)) : Option View := do
  guard (p.decl.locals.isEmpty && p.decl.foreignSymbol.isNone && !p.decl.isMethod)
  let c := p.decl.capabilities
  let entry ← boundary p.decl (·.live) c.entry
  let yes ← boundary p.decl (p.decl.liveOnExit true) c.yes
  let no ← boundary p.decl (p.decl.liveOnExit false) c.no
  let mut code : Array (Option Instruction) := Array.replicate p.code.size none
  let mut work := [0]
  while !work.isEmpty do
    let pc :: rest := work | break
    work := rest
    if code[pc]!.isSome then continue
    let lowered ← instruction p lookup pc
    code := code.set! pc (some lowered)
    work := Optimize.Reach.successors code pc ++ work
  return ⟨p, entry, (yes,no), code⟩

def views (graph : Values.Checked) : List (Option View) :=
  let targets := Std.HashMap.ofList (graph.procs.zipIdx.map fun (q,id) => (q.decl.name,(id,q.decl)))
  graph.procs.map (view · (targets[·]?))

def ofChecked (graph : Values.Checked) : Option (List View) := (views graph).mapM id

/-- These analyses only read the slot kinds of each block. Protocol state is
    checked at admission and separately inferred for a model certificate. -/
def View.analysis (v : View) : Language.Proc Standard.Ctx Standard.Op Standard.Cut :=
  let blocks := v.code.toList.zipIdx.map fun (ins,pc) =>
    let live := v.proc.occupied[pc]?.getD 0
    let slots := v.proc.decl.args.zipIdx.map fun (s,i) =>
      if !live.testBit i then System.Kind.vacant else if s.ty == .owner then .owner else .word
    (((slots,v.entry.1.2),v.entry.2),ins.getD (.ret false))
  ⟨v.entry,v.exits,blocks⟩

end Vive.Frame.WordGraph
