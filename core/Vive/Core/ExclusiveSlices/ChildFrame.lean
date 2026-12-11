-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.Lines
import Vive.Core.ExclusiveSlices.AdapterBody

/-! A worker replaces its leading children with one owner and two
    coordinates per child. Pair adapters compute these coordinates
    from a split point or two disjoint ranges within the parent. -/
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

inductive PairForm where
  | split | splitChild | ranges | rangesChild

/-- Pass through the ordinary suffix and both exit masks without changing
    their order. Each form checks its own bounds before forwarding. -/
def ChildFrame.wrapper (f : ChildFrame) (d : Proc) (n : Names) (form : PairForm) : Wrapper :=
  let ordinary := d.args.drop (children d).length
  let build := fun suffix (nested : Bool) (params locals : List String) before target coordinates =>
    let head := liveSlot n.root (.buf f.elem) :: params.map fun key => liveSlot key .word
    let args := head ++ ordinary
    {name := f.name ++ suffix, args, locals := locals.map fun key => {name := key, ty := .word},
     yes := outputs d head d.yes, no := outputs d head d.no, requiredReadOnly := d.requiredReadOnlyFor args,
     windows := if nested then [⟨1,2⟩] else d.childWindows,
     code := {before, target, args := coordinates ++ ordinary.map (·.name), edge := .otherwise n.refusal,
              after := [op "return" "ok", (op "return" "err").named n.refusal]} : Wrapper}
  let len := op "buffer.len" n.size [n.root]
  let le := fun a b => (op "le" a [b]).otherwise n.refusal
  match form with
  | .split =>
    build "_split" false [n.cut] [n.size,n.right]
      [len, le n.cut n.size, op "sub" n.right [n.size,n.cut]]
      f.name [n.root,"0",n.cut,n.cut,n.right]
  | .splitChild =>
    let boundary := n.first ++ "_end"
    build "_split_child" true [n.first,n.count,n.cut] [boundary,n.right]
      [le n.cut n.count, op "add" boundary [n.first,n.cut], op "sub" n.right [n.count,n.cut]]
      f.name [n.root,n.first,n.cut,boundary,n.right]
  | .ranges | .rangesChild =>
    let a := n.first ++ "_a"
    let b := n.first ++ "_b"
    let c := n.first ++ "_c"
    let e := n.first ++ "_e"
    if form matches .ranges then
      build "_ranges" false [a,b,c,e] [n.size] [len]
        (f.name ++ "_ranges_child") [n.root,"0",n.size,a,b,c,e]
    else
      -- Either pair may come first in storage. Keep the caller's order.
      let left := n.cut ++ "_width"
      let right := n.right ++ "_width"
      let pass := n.first ++ "_pass"
      let other := n.first ++ "_other"
      build "_ranges_child" true [n.first,n.count,a,b,c,e] [n.cut,left,n.right,right]
        [le a b, le c e, le b n.count, le e n.count,
         op "le" b [c,"->",pass,other], (le e a).named other,
         (op "add" n.cut [n.first,a]).named pass, op "sub" left [b,a],
         op "add" n.right [n.first,c], op "sub" right [e,c]]
        f.name [n.root,n.cut,left,n.right,right]

end Vive.Core.ExclusiveSlices
