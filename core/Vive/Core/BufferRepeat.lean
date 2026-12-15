-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

namespace Vive.Core.BufferRepeat

private def site := "<buffer.repeat>"

-- Use the block numbering of a concrete worker so specialization preserves
-- the body witness without a new annotation on procedures or archives.
private def block (i : Nat) := "block_" ++ toString i

private def steps : Array (List String) := #[
  ["buffer.init","dst","count","->",block 1,block 4],
  ["buffer.extend_to","dst","count","seed","->",block 2,block 3],
  ["return","ok"],
  ["drop","dst"],
  ["return","err"]]

private def labels := (List.range steps.size).map fun i => (block i,i)

def worker (name origin : String) : Proc := Id.run do
  let t := Ty.var "T"
  let args : List Slot := [{name := "dst", ty := .buf t},
    {name := "count", ty := .word, live := true}, {name := "seed", ty := t, live := true}]
  return {
    name, params := ["T"], args, locals := [], requiredReadOnly := [1,2],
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
