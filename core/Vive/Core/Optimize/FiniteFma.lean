-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.FiniteFma.Plan
import Vive.Core.Optimize.FmaGroups
import Vive.Core.Optimize.WordUpdate
import Vive.Core.Optimize.Inputs

namespace Vive.Core.FiniteFma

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

private abbrev Group := FmaGroups.Lane × List FmaGroups.Lane
private abbrev Groups := Std.HashMap String (Thunk (Option Group))

private def group? (p : Checked) (helper : CheckedProc) : Option Group := do
  let g ← FmaGroups.find? p helper 0
  let some (.ret true) := helper.code[g.last]? | none
  guard (g.first.offset == 0 && g.first.index ≥ helper.decl.args.length)
  return (g.first,g.lanes)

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

private def row? (groups : Groups) (f : CheckedProc) (head : Nat) : Option Row := do
  let (count,finish,body) ← (f.code[head]?).bind guard?
  let call ← (f.code[body]?).bind call?
  guard (call.windows.length == 2 && call.args.length == 10 && call.args.Nodup)
  let (first,lanes) ← (← groups[call.name]?).get
  let r ← registers? call first lanes
  let back ← back? f head count call.next r
  return ⟨f.decl.name,head,back,finish,r.left,r.right,r.first,r.second,count,r.accs⟩

private def byteInput (f : CheckedProc) (inputs : InputPlan) (i : Nat) : Bool :=
  (f.decl.args[i]?).any (fun slot => slot.ty.byteCarrier == .bytes && slot.live) &&
    (inputs[f.decl.name]?.getD []).contains i

private def site? (f : CheckedProc) (inputs : InputPlan) (rows : Std.HashMap String Row)
    (enclosing? : Nat → Option Nat) (ins : Instr) (pc : Nat) : Option (Nat × Nat × Nat × String) := do
  let call ← call? ins
  let row ← rows[call.name]?
  guard (!call.windows.any fun w => w.position == row.left || w.position == row.right)
  let left ← call.args[row.left]?
  let right ← call.args[row.right]?
  guard (byteInput f inputs left && byteInput f inputs right)
  let bound ← enclosing? pc
  return (left,right,bound,call.name)

private def caller? (f : CheckedProc) (inputs : InputPlan) (rows : Std.HashMap String Row)
    (enclosing? : Nat → Option Nat) : Option Caller := Id.run do
  let mut caller : Option Caller := none
  for h : pc in [:f.code.size] do
    let some (left,right,bound,name) := site? f inputs rows enclosing? f.code[pc] pc | continue
    let c := caller.getD ⟨f.decl.name,left,right,bound,[]⟩
    if c.left == left && c.right == right && c.bound == bound then
      caller := some {c with calls := (pc,name) :: c.calls}
  return caller.map fun c => {c with calls := c.calls.reverse}

/-- Keep the descriptor pair and bound of the first matched call. Filtering
    by worker eligibility or the final selection cannot change that pair. -/
def Caller.restrict (c : Caller) (selected : String → Bool) : Option Caller :=
  let calls := c.calls.filter fun (_,name) => selected name
  if calls.isEmpty then none else some {c with calls}

def build (p : Checked) (inputs : InputPlan) (headers : String → Array Nat)
    (enclosing? : String → Nat → Option Nat) (eligible : String → Bool) : Plan := Id.run do
  if !p.procs.any (fun f => f.code.any fun
      | .step (.scalar _ (.fma .binary32 ..)) .. => true | _ => false) then return {}
  if p.procs.any (fun f => f.decl.nativeLeaf.isSome || f.code.any fun
      | .step .joinStart .. => true | _ => false) then return {}
  -- Rows can call the same eight-lane group. Decode each such helper once.
  let groups : Groups := p.procs.foldl (fun groups helper =>
    if helper.decl.args.length == 10 && helper.decl.args.all (·.live) then
      groups.insert helper.decl.name (Thunk.mk fun _ => group? p helper)
    else groups) {}
  let mut rows : Std.HashMap String Row := {}
  for f in p.procs do
    let some row := (headers f.decl.name).findSome? (row? groups f) | continue
    if byteInput f inputs row.left && byteInput f inputs row.right then
      rows := rows.insert row.name row
  if rows.isEmpty then return {}
  let mut used : Std.HashSet String := {}
  let mut callers := {}
  for f in p.procs do
    let some c := caller? f inputs rows (enclosing? f.decl.name) | continue
    let some c := c.restrict eligible | continue
    callers := callers.insert c.name c
    for (_,name) in c.calls do used := used.insert name
  return ⟨rows.filter (fun name _ => used.contains name),callers⟩

/-- A successful preflight covers the last byte of every original lane.
    Keeping division on the remaining extent avoids computing a wrapping end. -/
theorem lane_in_view {size start groups block lane : Nat}
    (starts : start ≤ size) (covers : groups ≤ (size-start)/32)
    (member : block < groups) (within : lane < 8) :
    start + 32*block + 4*lane + 4 ≤ size := by omega

end Vive.Core.FiniteFma
