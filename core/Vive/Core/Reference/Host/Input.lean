-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Reference.Operands

namespace Vive.Core

open Reference

/-- External buffers are borrowed, not allocations owned by the program. -/
inductive HostInput where
  | boolean (b : Bool) | text (s : String) | record (name : String) (fields : List HostInput) | slice (items : List HostInput)
  | word (n : UInt64) | span (words : Subarray UInt64) | bytes (data : ByteArray) | mutbytes (data : ByteArray)
  | fp (p : IEEE.Precision) (bits : IEEE.Raw p)

/-- Atomic host inputs can add at most one byte region. -/
def HostInput.bindAtom (input : HostInput) (ty : Ty)
    (regions : Array ByteArray) : Result (Value × Array ByteArray) := do
  let bytes := fun (data : ByteArray) => (Value.byteView ⟨regions.size,0,data.size⟩, regions.push data)
  let integer := fun (d : IntDomain) (n : UInt64) => do
    let value := d.rep.decode n
    unless intWord value == n && d.contains value do throw s!"host integer is outside {ty.spelling}"
    return (integerValue d n,regions)
  match ty, input with
  | .word, .word n => return (.word n,regions)
  | .integer d, .word n => integer d.storage n
  | .octet, .word n => integer .octet n
  | .span, .span words => return (.span words,regions)
  | .bytes, .bytes data | .packedBytes false _, .bytes data
  | .mutbytes, .mutbytes data | .packedBytes true _, .mutbytes data => return bytes data
  | .boolean, .boolean b => return (.word (if b then 1 else 0),regions)
  | .host .text, .text s => return bytes s.toUTF8
  | .fp p, .fp q bits =>
    unless p == q do throw s!"expected {p.spelling} host input"
    return (.fp q bits,regions)
  | _, _ => throw s!"expected {ty.spelling} host input"

/-- Bind a host value against its checked declaration. Nested strings share
    the call's byte-region table, and record fields follow declaration order. -/
def bindHostInput (p : Checked) (ty : Ty) (input : HostInput)
    (regions : Array ByteArray) : Result (Value × Array ByteArray) := do
  match ty, input with
  | .host (.record name), .record actual fields =>
    let some r := p.records.find? (·.name == name) | throw s!"unknown host record '{name}'"
    unless name == actual && fields.length == r.fields.length do throw s!"expected the fields of '{name}'"
    let mut values := []
    let mut memory := regions
    for pair in r.fields.zip fields do
      let (v,next) ← bindHostInput p pair.1.ty pair.2 memory
      values := v :: values
      memory := next
    return (.reference (.record values.reverse),memory)
  | _, .slice items =>
    let some elem := ty.hostElement? | throw s!"expected {ty.spelling} host input"
    let mut values := #[]
    let mut memory := regions
    for item in items do
      let (v,next) ← bindHostInput p elem item memory
      values := values.push v
      memory := next
    return (.slice values 0 values.size,memory)
  | _, _ => input.bindAtom ty regions
termination_by sizeOf input
decreasing_by
  · simp_wf
    have := List.sizeOf_lt_of_mem (List.of_mem_zip ‹(pair.1, pair.2) ∈ r.fields.zip fields›).2
    omega
  · simp_wf
    have := List.sizeOf_lt_of_mem ‹item ∈ items›
    omega

end Vive.Core
