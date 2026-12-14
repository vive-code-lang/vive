-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.Lines
import Vive.Core.ExclusiveSlices.AdapterBody

/-! A worker replaces its leading children with one owner and two
    coordinates per child. Adapters check a window, a split point
    or two disjoint ranges within the parent. -/
namespace Vive.Core.ExclusiveSlices
open AdapterBody

structure ChildFrame where
  name : String
  elem : Ty
  spans : List Child

def ChildFrame.head (f : ChildFrame) (n : Names) : List Slot :=
  liveSlot n.root (.buf f.elem) :: f.spans.flatMap fun c =>
    [liveSlot c.first .word, liveSlot c.count .word]

private def outputs (d : Proc) (head : List Slot) (xs : List String) : List String :=
  let cs := children d
  head.map (·.name) ++ xs.filter fun name => !cs.any (·.name == name)

def ChildFrame.worker (f : ChildFrame) (d : Proc) (n : Names) (rows : Array Line) : Proc :=
  let head := f.head n
  let args := head ++ d.args.drop (children d).length
  -- A shared view retains its child's start slot. Keep its authored
  -- parameter name for diagnostics even when siblings share the root.
  let starts := f.spans.map fun c => (c.first,(d.sourceSlots.lookup c.name).getD c.name)
  {d with
   name := f.name, sourceSlots := starts ++ d.sourceSlots, isPrivate := true, args, requiredReadOnly := d.requiredReadOnlyFor args,
   yes := outputs d head d.yes, no := outputs d head d.no, body := rows}

/-- Pass through the ordinary suffix and both exit masks without changing
    their order. Each form checks its own bounds before forwarding. -/
def ChildFrame.wrapper (f : ChildFrame) (d : Proc) (n : Names) (form : PairForm) : Wrapper :=
  let ordinary := d.args.drop (children d).length
  let early := n.refusal ++ "_bounds"
  let drops := AdapterBody.drops (Std.HashSet.ofList d.no) ordinary
  -- The handler can edit its inputs on refusal. A separate return keeps
  -- those results out of the SSA joins for rejected bounds.
  let refuse := op "return" "err"
  let bounds := (drops ++ [refuse]).modify 0 (·.named early)
  let (kind,child) := match form with
    | .child k => (k,true)
    | .owner k => (k,false)
  let size := if child then n.count else n.size
  let build := fun (params locals : List String) checks coordinates =>
    let params := if child then n.first :: n.count :: params else params
    let locals := if child then locals else n.size :: locals
    let before := if child then checks else op "buffer.len" size [n.root] :: checks
    let head := liveSlot n.root (.buf f.elem) :: params.map fun key => liveSlot key .word
    let args := head ++ ordinary
    {name := f.name ++ form.suffix, args, locals := locals.map fun key => {name := key, ty := .word},
     yes := outputs d head d.yes, no := outputs d head d.no, requiredReadOnly := d.requiredReadOnlyFor args,
     windows := if child then [⟨1,2⟩] else d.childWindows,
     code := {before, target := f.name, args := n.root :: coordinates ++ ordinary.map (·.name), edge := .otherwise n.refusal,
              after := [op "return" "ok", refuse.named n.refusal] ++ bounds} : Wrapper}
  let le := fun a b => (op "le" a [b]).otherwise early
  match kind with
  | .split =>
    let check := le n.cut size
    let width := op "sub" n.right [size,n.cut]
    if child then
      let boundary := n.first ++ "_end"
      build [n.cut] [boundary,n.right] [check,op "add" boundary [n.first,n.cut],width]
        [n.first,n.cut,boundary,n.right]
    else build [n.cut] [n.right] [check,width] ["0",n.cut,n.cut,n.right]
  | .window =>
    let a := n.first ++ "_a"
    let b := n.first ++ "_b"
    -- Check the count against the remaining length before translating
    -- the relative offset into an absolute position.
    let check := [le a size, op "sub" n.right [size,a], le b n.right]
    if child then
      build [a,b] [n.right,n.cut] (check ++ [op "add" n.cut [n.first,a]]) [n.cut,b]
    else build [a,b] [n.right] check [a,b]
  | .ranges =>
    let a := n.first ++ "_a"
    let b := n.first ++ "_b"
    let c := n.first ++ "_c"
    let e := n.first ++ "_e"
    let left := n.cut ++ "_width"
    let right := n.right ++ "_width"
    let pass := n.first ++ "_pass"
    let other := n.first ++ "_other"
    -- Either pair may come first in storage. Keep the caller's order.
    let check := [le a b, le c e, le b size, le e size,
      op "le" b [c,"->",pass,other], (le e a).named other]
    let widthA := op "sub" left [b,a]
    let widthB := op "sub" right [e,c]
    if child then
      build [a,b,c,e] [n.cut,left,n.right,right]
        (check ++ [(op "add" n.cut [n.first,a]).named pass,widthA,op "add" n.right [n.first,c],widthB])
        [n.cut,left,n.right,right]
    else build [a,b,c,e] [left,right] (check ++ [widthA.named pass,widthB]) [a,left,c,right]

end Vive.Core.ExclusiveSlices
