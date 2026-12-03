-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteIO.Conditional

/-! Parse complete C element operations, including both arms of
    conditional compilation, before interpreting a chosen host. -/
namespace ViveProofs.Renderer.ByteIO
open Vive.Core

def parseElement (form : Form) (addr : String) (lines : List String) : Option Program := do
  let (alt,body) ← splitProgram form addr lines
  let lanes ← match form with
    | .load => do
      let [line] := body | none
      readStatement addr line
    | .store => body.mapM (storeStatement addr)
  return ⟨lanes,alt⟩

private theorem read_form (l : ByteLayout) (addr : String) :
    Native.readElement l addr = conditional .load addr (layout l).alternative [loadLine l addr] := by
  cases l <;> rfl

private theorem write_form (l : ByteLayout) (addr : String) :
    Native.writeElement l addr = conditional .store addr (layout l).alternative (storeLines l addr) := by
  cases l <;> rfl

theorem parse_read (l : ByteLayout) (addr : String) :
    parseElement .load addr (Native.readElement l addr) = some (layout l) := by
  have all := split_conditional .load addr (layout l).alternative (rows := [loadLine l addr])
    ⟨_,[],rfl,rfl⟩
  simp only [parseElement,read_form,all,read_statement,Option.bind_eq_bind,Option.some_bind]
  rfl

theorem parse_write (l : ByteLayout) (addr : String) :
    parseElement .store addr (Native.writeElement l addr) = some (layout l) := by
  have all := split_conditional .store addr (layout l).alternative (rows := storeLines l addr) (by
    unfold storeLines
    cases eq : lanes l with
    | nil => exact (nonempty l eq).elim
    | cons x tail => exact ⟨_,_,rfl,store_head addr x⟩)
  simp only [parseElement,write_form,all,Option.bind_eq_bind,Option.some_bind]
  simp only [storeLines,list_statement,Option.some_bind]
  rfl

/-- Execute the parsed unsigned C expression on a given byte range. -/
def read (host : Host) (addr : String) (lines : List String) (source : Nat → UInt8) :=
  (parseElement .load addr lines).map (·.read host source)

/-- Return physical byte updates from the parsed C statements. -/
def write (host : Host) (addr : String) (lines : List String) (value : UInt64) :=
  (parseElement .store addr lines).map (·.write host value)

theorem read_source (l : ByteLayout) (addr : String) (host : Host) (v : Reference.ByteView)
    (m : Reference.Memory) (i : Nat) :
    read host addr (Native.readElement l addr) (fetch v m i) = some (v.wordAt m i l) := by
  simp [read,parse_read,read_eq]

theorem write_source (l : ByteLayout) (addr : String) (host : Host) (value : UInt64) :
    write host addr (Native.writeElement l addr) value = some (updates l value) := by
  simp [write,parse_write,write_eq]

end ViveProofs.Renderer.ByteIO
