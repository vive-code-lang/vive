-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

namespace Vive.Core.BufferRepeat

private def site := "<buffer.repeat>"

-- Use the block numbering of a concrete worker so specialization preserves
-- the body witness without a new annotation on procedures or archives.
private def block (i : Nat) := "block_" ++ toString i

private def steps : Array (List String) := Id.run do
  let next := block 4
  let done := block 10
  let discard := block 11
  return #[
    ["buffer.init","dst","count","->",block 1,block 12],
    ["eq","count","0","->",done,block 2],
    ["dup","first","seed"],
    ["buffer.put","dst","first","->",next,block 13],
    ["buffer.len","size","dst"],
    ["lt","size","count","->",block 6,done],
    ["sub","room","count","size"],
    ["select.lt","stop","room","size","room","size"],
    ["buffer.extend_within","dst","0","stop","->",block 9,discard],
    ["jump",next],
    ["return","ok"],
    ["drop","dst"],
    ["return","err"],
    -- A refused put still holds the copy. Settle it before the buffer.
    ["drop","first","->",discard,discard]]

private def labels := (List.range steps.size).map fun i => (block i,i)

def worker (name origin : String) : Proc := Id.run do
  let t := Ty.var "T"
  let args : List Slot := [{name := "dst", ty := .buf t},
    {name := "count", ty := .word, live := true}, {name := "seed", ty := t, live := true}]
  let locals : List Slot := {name := "first",ty := t} ::
    ["size","room","stop"].map fun name => {name,ty := .word}
  return {
    name, params := ["T"], args, locals, requiredReadOnly := [1,2],
    yes := ["dst","count","seed"], no := ["count","seed"],
    labels, body := steps.map fun words => {location := site, content := .text words},
    location := site, origin, isPrivate := true}

def element? (d : Proc) : Option Ty := do
  guard (d.location == site && d.labels == labels && d.body.map (·.words) == steps)
  let [dst,count,seed] := d.args | none
  guard (dst.name == "dst" && count.name == "count" && seed.name == "seed" &&
    dst.ty == .buf seed.ty && count.ty == .word)
  return seed.ty

end Vive.Core.BufferRepeat
