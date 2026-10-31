-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Optimize.FmaGroups
import Vive.Values.Optimize.WordUpdate
import Vive.Values.Native.InputPlan

namespace Vive.Values.FiniteFma

/-- The source loop advances both byte cursors by one group before decreasing
    its remaining count. The floats follow the byte offsets in the helper,
    independently of the order of its formal parameters. -/
structure Row where
  name : String
  head : Nat
  back : Nat
  finish : Nat
  left : Nat
  right : Nat
  first : Nat
  second : Nat
  count : Nat
  accumulators : List Nat

private def cursor? (windows : List CallWindow) (pos : Nat) : Option Nat := do
  let w ← windows.find? (·.position == pos)
  let .reg cursor := w.start | none
  guard (w.count == .lit 32)
  return cursor

private structure Call where
  name : String
  args : List Nat
  windows : List CallWindow
  next : Nat

private def call? : Instr → Option Call
  | .step (.call name [] args windows) next _ => some ⟨name,args,windows,next⟩
  | _ => none

private def guard? : Instr → Option (Nat × Nat × Nat)
  | .step (.cmp .eq (.reg count) (.lit n)) exit body =>
    if n == 0 then some (count,exit,body) else none
  | _ => none

private def jump? : Instr → Option Nat
  | .jump target => some target
  | _ => none

private structure Registers where
  left : Nat
  right : Nat
  first : Nat
  second : Nat
  accs : List Nat

private def registers? (call : Call) (first : FmaGroups.Lane) (lanes : List FmaGroups.Lane) :
    Option Registers := do
  let left ← call.args[first.left]?
  let right ← call.args[first.right]?
  let a ← cursor? call.windows first.left
  let b ← cursor? call.windows first.right
  let accs ← lanes.mapM fun l => call.args[l.acc]?
  return ⟨left,right,a,b,accs⟩

private def groupRegisters? (p : Checked) (call : Call) : Option Registers := do
  guard (call.windows.length == 2 && call.args.length == 10 && call.args.Nodup)
  let helper ← p.procs.find? (·.decl.name == call.name)
  guard (helper.decl.foreignSymbol.isNone && helper.decl.args.length == 10 && helper.decl.args.all (·.live))
  let g ← FmaGroups.find? p helper 0
  let some (.ret true) := helper.code[g.last]? | none
  guard (g.first.offset == 0 && g.first.index ≥ call.args.length)
  registers? call g.first g.lanes

private def distinct (slots : List Nat) : Bool := decide slots.Nodup

private def back? (f : CheckedProc) (head count next : Nat) (r : Registers) : Option Nat := do
  guard (distinct ([r.left,r.right,r.first,r.second,count] ++ r.accs))
  let i ← WordUpdate.read? f next
  let j ← WordUpdate.read? f i.yes
  guard (i.delta == 32 && j.delta == 32 &&
    ((i.slot == r.first && j.slot == r.second) || (i.slot == r.second && j.slot == r.first)))
  let remaining ← WordUpdate.read? f j.yes
  guard (remaining.slot == count && remaining.delta == -1)
  let back := remaining.yes
  let target ← (f.code[back]?).bind jump?
  guard (target == head)
  return back

def row? (p : Checked) (f : CheckedProc) (head : Nat) : Option Row := do
  let (count,finish,body) ← (f.code[head]?).bind guard?
  let call ← (f.code[body]?).bind call?
  let r ← groupRegisters? p call
  let back ← back? f head count call.next r
  return ⟨f.decl.name,head,back,finish,r.left,r.right,r.first,r.second,count,r.accs⟩

structure Caller where
  name : String
  left : Nat
  right : Nat
  bound : Nat
  calls : List (Nat × String)

structure Plan where
  rows : List Row := []
  callers : List Caller := []

private def byteInput (f : CheckedProc) (inputs : Native.InputPlan) (i : Nat) : Bool :=
  (f.decl.args[i]?).any (fun slot => slot.ty == .bytes && slot.live) &&
    (inputs[f.decl.name]?.getD []).contains i

/-- The enclosing counter is a cost heuristic. Correctness depends on using
    the same retained immutable formals at the call and at the entry test. -/
private def enclosing? (f : CheckedProc) (code : List (Instr × Nat)) (pc : Nat) : Option Nat :=
  code.findSome? fun (ins,head) => do
    let .step (.cmp .lt (.reg _) (.reg limit)) enter _ := ins | none
    guard (head < pc && enter ≤ pc && (f.decl.args[limit]?).any (fun s => s.ty == .word && s.live))
    guard (code.any fun (line,atPC) => atPC > pc && jump? line == some head)
    return limit

private def site? (f : CheckedProc) (inputs : Native.InputPlan) (rows : List Row)
    (code : List (Instr × Nat)) (ins : Instr) (pc : Nat) : Option (Nat × Nat × Nat × Nat × String) := do
  let call ← call? ins
  let row ← rows.find? (·.name == call.name)
  guard (!call.windows.any fun w => w.position == row.left || w.position == row.right)
  let left ← call.args[row.left]?
  let right ← call.args[row.right]?
  guard (byteInput f inputs left && byteInput f inputs right)
  let bound ← enclosing? f code pc
  return (left,right,bound,pc,call.name)

private def caller? (f : CheckedProc) (inputs : Native.InputPlan) (rows : List Row) : Option Caller := do
  let code := f.code.toList.zipIdx
  let candidates := code.filterMap fun (ins,pc) => site? f inputs rows code ins pc
  let (left,right,bound,_,_) ← candidates.head?
  let sites := candidates.filterMap fun (a,b,n,pc,name) =>
    if a == left && b == right && n == bound then some (pc,name) else none
  return ⟨f.decl.name,left,right,bound,sites⟩

def build (p : Checked) (inputs : Native.InputPlan) : Plan := Id.run do
  if !p.procs.any (fun f => f.code.any fun
      | .step (.scalar _ (.fma .binary32 ..)) .. => true | _ => false) then return {}
  if p.procs.any (fun f => f.decl.foreignSymbol.isSome || f.code.any fun
      | .step .joinStart .. => true | _ => false) then return {}
  let rows := p.procs.filterMap fun f => do
    let row ← (List.range f.code.size).findSome? (row? p f)
    guard (byteInput f inputs row.left && byteInput f inputs row.right)
    return row
  if rows.isEmpty then return {}
  let callers := p.procs.filterMap fun f => caller? f inputs rows
  let rows := rows.filter fun row => callers.any fun c => c.calls.any (·.2 == row.name)
  return ⟨rows,callers⟩

/-- A successful preflight covers the last byte of every original lane.
    Keeping division on the remaining extent avoids computing a wrapping end. -/
theorem lane_in_view {size start groups block lane : Nat}
    (starts : start ≤ size) (covers : groups ≤ (size-start)/32)
    (member : block < groups) (within : lane < 8) :
    start + 32*block + 4*lane + 4 ≤ size := by omega

end Vive.Values.FiniteFma
