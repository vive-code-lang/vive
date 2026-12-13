-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Chunks
import Vive.Compiler.Correspondence.Framed.Decisions
import Vive.Surface.Frame.CallScope.Methods

/-! S-FRAME-001. A byte write starts at a valid offset. The ordinary
    sequence publishes one byte per successful step, including a prefix
    ending at a short destination. For a fully fitting literal the
    replacement stores use the fields proved in Chunks. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site Token)

private def literal (site : Site) (data : List UInt8) (base start out done_ : String) : Read String := do
  let count := toString data.length
  let short ← label
  let area ← temporary "mutbytes"
  effect site "bytes.window" [area, base, start, count] (.otherwise short)
  let mut pos := 0
  for c in chunks data do
    effect site "bytes.write" [area, toString pos, c.layout.spelling, toString c.payload] .propagate
    pos := pos + c.layout.bytes
  effect site "drop" [area]
  effect site "add" [out, start, count]
  goto site done_
  mark site short
  return count

private def length (site : Site) (src : String) : Read String := do
  let n ← temporary
  effect site "bytes.len" [n, src]
  return n

private def bytewise (site : Site) (base start src count : String) : Read Unit := do
  let i ← temporary
  let position ← temporary
  let byte ← temporary
  let test ← label
  let done_ ← label
  effect site "set" [i, "0"]
  mark site test
  effect site "lt" [i, count] (.otherwise done_)
  effect site "add" [position, start, i]
  effect site "bytes.load" [byte, src, i] .propagate
  effect site "bytes.store" [base, position, byte] .propagate
  effect site "add" [i, i, "1"]
  goto site test
  mark site done_

def copyBytes? (t : Token) (args : List Input) (dst : Option String) : Read (Option String) := do
  unless t.text.endsWith ".write" && (← read).source.body.logical.isSome do return none
  let [root, _] := t.text.splitOn "." | return none
  let base ← name root
  let some ty ← typeOf base | return none
  unless (← read).calls.writesBytes t.selectorSite ty "write" do return none
  let [offset, source] := args | throw "expected an offset and a byte source"
  let site := t.toSite
  let (start, src) ← offset.pair source
  let out ← result dst
  let done_ ← label
  effect site "le" [start, ← length site base] .propagate
  let count ← if Core.ByteLiterals.quoted src then do
    let data ← liftM (Core.ByteLiterals.decode src)
    literal site data.toList base start out done_
  else length site src
  bytewise site base start src count
  effect site "add" [out, start, count]
  mark site done_
  return some out

end Vive.Compiler.Correspondence.Framed
