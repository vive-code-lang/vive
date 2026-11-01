-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.LowLevel
import Vive.Values.Check.Capabilities
import Vive.Values.KeyLower
import Vive.Optimize.LiveBlocks

namespace Vive.Compiler.Scheduler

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

private def instruction (p : CheckedProc) (lookup : String → Option (Nat × Proc)) (pc : Nat) : Option LowLevel.Instruction := do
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

private partial def procedure (p : CheckedProc) (lookup : String → Option (Nat × Proc)) : Option LowLevel.Procedure := do
  guard (p.decl.locals.isEmpty && p.decl.foreignSymbol.isNone && !p.decl.isMethod)
  let c := p.decl.capabilities
  let entry ← boundary p.decl (·.live) c.entry
  let yes ← boundary p.decl (p.decl.liveOnExit true) c.yes
  let no ← boundary p.decl (p.decl.liveOnExit false) c.no
  let mut code : Array (Option LowLevel.Instruction) := Array.replicate p.code.size none
  let mut work := [0]
  while !work.isEmpty do
    let pc :: rest := work | break
    work := rest
    if code[pc]!.isSome then continue
    let lowered ← instruction p lookup pc
    code := code.set! pc (some lowered)
    work := Optimize.Reach.successors code pc ++ work
  let blocks := code.toList.zipIdx.filterMap fun (op,pc) => op.map (pc, ·)
  let numbers := Std.HashMap.ofList ((blocks.map Prod.fst).zipIdx)
  return ⟨entry,(yes,no), blocks.map fun (_,op) => op.retarget (fun j => numbers[j]!)⟩

/-- Optional proof and native optimization for a reachable, concrete graph.
    The language checker has already admitted every call and its actual slots.
    The modeled scheduler can represent contiguous argument ranges and exact
    block states. Other graphs execute with the general activation layout. -/
def certify (graph : Checked) : Option LowLevel.Checked := do
  let targets := Std.HashMap.ofList (graph.procs.zipIdx.map fun (q,id) => (q.decl.name,(id,q.decl)))
  let source ← graph.procs.mapM (procedure · (targets[·]?))
  let symbols := graph.procs.toArray.map fun q =>
    {name := q.decl.name, origin := q.decl.origin, isPrivate := q.decl.isPrivate,
     slots := q.decl.args.map (fun s => ⟨s.name,s.brand.map fun b => (b.frame,b.index)⟩) : FrameCalls.Proc}
  (LowLevel.certify symbols (graph.procs.toArray.map (·.decl.cold)) source).toOption

end Vive.Compiler.Scheduler
