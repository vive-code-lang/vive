-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import Vive.Core.Reference.Library.ByteIO.Writer
import Vive.Core.Reference.Library.ByteIO.RoundTrip

/-! Compose a selected packed-field writer and reader at the same
    offset, including signed payloads and caller-selected order. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace ByteFields
open Reference Reference.Library.ByteIO
inductive Codec where | le16 | le32 | ordered | signed
  deriving DecidableEq
def Codec.all := [Codec.le16,.le32,.ordered,.signed]
def Codec.format : Codec → Format
  | .le16 => ⟨.u16,false⟩
  | .le32 => ⟨.u32,false⟩
  | .ordered => ⟨.u32,true⟩
  | .signed => ⟨.i16,true⟩
def Codec.suffix : Codec → String
  | .le16 => "le16" | .le32 => "le32" | .ordered => "u32_order" | .signed => "i16_order"
def Codec.get (c : Codec) := "read_"++c.suffix
def Codec.put (c : Codec) := "write_"++c.suffix
def query (f : Format) :=
  let width := match f.width with | .u16 => "u16" | .u32 => "u32" | .i16 => "i16"
  width ++ (if f.dynamic then " in little endian at order zero and big endian at other orders" else " in little endian")
def readRule (f : Format) := rule "ByteIO.reading" "byte view and unsigned relative offset"
  ("reads " ++ query f ++ (if f.width = .i16 then " as a sign-extended word" else " as a word"))
  "refuses an incomplete field" "retains all inputs and memory" "constant" (reading f) (Reader.read? f)
def putRule (f : Format) := rule "ByteIO.writing" "mutable byte view, relative offset and word input"
  ("writes " ++ query f) "refuses an incomplete field or a value outside its range before writing"
  "retains all inputs and confines changes to the field" "constant" (writing f) (Writer.write? f)
def Codec.rule? (name : String) (c : Codec) :=
  if name == c.get then some (readRule c.format)
  else if name == c.put then some (putRule c.format) else none

structure Family (lib : Inventory files) (c : Codec) where
  reader : Worker lib c.get [] (readRule c.format)
  writer : Worker lib c.put [] (putRule c.format)
def certify (lib : Inventory files) (c : Codec) : Result (Family lib c) := do
  return ⟨← Worker.read lib c.get [] _,← Worker.read lib c.put [] _⟩
def returned (f : Format) (r : Probe) (x : UInt64) : Library.Adapter.Call :=
  ⟨r.frame f none,r.mem,r.policy,0,true,r.frame f (some x),r.mem⟩
def committed (f : Format) (r : Update) (m : Memory) : Library.Adapter.Call :=
  ⟨r.frame f,r.mem,r.policy,0,true,r.frame f,m⟩
theorem Family.readback (family : Family lib c) (r : Update) (live : Library.Bytes.Backed r.mem r.view) (ext : r.view.external)
    (extent : r.toProbe.fits c.format) (representable : c.format.width.accepts r.value) :
    family.writer.runs (committed c.format r (r.commit c.format)) ∧
    family.reader.runs (returned c.format (following r c.format) r.value) := by
  have yes := (accepted r c.format).mpr ⟨extent,representable,ext⟩
  have put := family.writer.executes r
  change family.writer.runs (writing c.format r) at put
  have get := family.reader.executes (following r c.format)
  change family.reader.runs (reading c.format (following r c.format)) at get
  simp only [writing,yes,decide_true,↓reduceIte] at put
  rw [reading,read_after_write r yes live] at get
  exact ⟨put,get⟩
theorem Family.restore (family : Family lib c) (r : Probe) (live : Library.Bytes.Backed r.mem r.view) (ext : r.view.external)
    (extent : r.fits c.format) :
    let x := received r c.format
    family.reader.runs (returned c.format r x.value) ∧ family.writer.runs (committed c.format x r.mem) := by
  have get := family.reader.executes r
  change family.reader.runs (reading c.format r) at get
  have put := family.writer.executes (received r c.format)
  change family.writer.runs (writing c.format (received r c.format)) at put
  simp only [reading,Probe.read,extent,↓reduceIte] at get
  simp only [writing,writable r extent ext,decide_true,↓reduceIte,write_after_read r extent live] at put
  exact ⟨get,put⟩
end ByteFields

end ViveProofs.Libraries.Authored
