-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.Native.Region

/-- Only spans read or written by a numeric region participate. Length-only
    inputs carry no C alias obligations. Two read-only spans may overlap. -/
structure ViewAccess where
  written : Array Bool
  writers : List Nat
  readers : List Nat

def ViewAccess.ofProc (p : CheckedProc) : ViewAccess := Id.run do
  let size := p.decl.args.length
  let mut read := Array.replicate size false
  let mut written := Array.replicate size false
  for instruction in p.code do
    match instruction with
    | .step (.byteLoad _ view ..) .. => read := read.set! view true
    | .step (.byteStore view ..) .. => written := written.set! view true
    | _ => pure ()
  let slots := List.range size
  return ⟨written, slots.filter (written[·]!), slots.filter fun i => read[i]! && !written[i]!⟩

/-- The region dispatcher is also used for internal calls. Check its actual
    subviews before granting a writable C formal exclusive access. -/
def ViewAccess.condition (access : ViewAccess) (place : Nat → String) : Option String := do
  guard (!access.writers.isEmpty)
  let views := access.writers ++ access.readers
  guard (views.length > 1)
  let spans := views.map fun i => "{ " ++ place i ++ ".data, " ++ place i ++ ".len }"
  return "vv_byte_views_disjoint((const vv_bytes[]){" ++ String.intercalate ", " spans ++ "}, " ++
    toString access.writers.length ++ ", " ++ toString views.length ++ ")"

end Vive.Core.Native.Region
